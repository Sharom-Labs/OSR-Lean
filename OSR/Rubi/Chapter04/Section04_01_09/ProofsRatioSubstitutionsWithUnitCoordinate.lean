module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules011To042
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_01_09.ProofsRatioSubstitutionsWithScaleAndCofactorPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def ratioSample {𝕜 : Type} [DivisionRing 𝕜] (s : String) : 𝕜 :=
  if s = "n" then 2 else if s = "n2" then 4 else if s = "m" then 1 / 2 else 1

private def negativeWrittenScale (𝕜 : Type) [DivisionRing 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.none with fn := fun _ _ => -1, fnDefined := fun _ _ => True }

private theorem sin_one_positive : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private theorem cos_one_positive : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

private theorem ratio_real_source : ∀ᶠ x : ℝ in 𝓝 0, 0 < Real.sin (1 + x) ∧ 0 < Real.cos (1 + x) := by
  have hs : Continuous (fun x : ℝ => Real.sin (1 + x)) := Real.continuous_sin.comp (continuous_const.add continuous_id)
  have hc : Continuous (fun x : ℝ => Real.cos (1 + x)) := Real.continuous_cos.comp (continuous_const.add continuous_id)
  exact (hs.continuousAt.eventually (Ioi_mem_nhds (by simpa using sin_one_positive))).and
    (hc.continuousAt.eventually (Ioi_mem_nhds (by simpa using cos_one_positive)))

private theorem half_not_int_real (j : ℤ) : (1 / 2 : ℝ) ≠ j := by
  intro h
  have hm : (2 : ℝ) * j = 1 := by linarith
  have : (2 : ℤ) * j = 1 := by exact_mod_cast hm
  omega

/-- With written scale `f=-1` and `m=1/2`, the positive trigonometric source is sent to the negative axis of the residual power. -/
theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution_not_holds_real :
    ¬ rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.heads .real := by
  intro h
  let E := negativeWrittenScale ℝ
  have hE : E.Admits HeadSemantics.real rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.heads := by
    intro head hh; simp [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.heads] at hh
  have hm := (h.2 E hE)
  let r := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution
  change r.HoldsOnDomain _ _ _ _ r.body at hm
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl ratioSample (0 : ℝ) ?_ ?_
    (r.integrals[0]) (by simp [r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution]) ?_ hm
  · have K := PowerDerivativeLaws.realWithHeads E
    norm_num [Complex.cpow_neg_one, K.pow_neg_one, r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, ratioSample, E, negativeWrittenScale,
      ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.fnDefined,
      PowerExtension.realWithHeads, intValue?_eq_some_iff, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
  · filter_upwards [ratio_real_source] with x hv
    have hb : 0 < Real.cot (1 + x) := by
      simpa [Real.cot_eq_cos_div_sin] using div_pos hv.2 hv.1
    real_defined [r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, ratioSample, E, negativeWrittenScale,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update, PowerExtension.realWithHeads, real_powDefined_iff,
      intValue?_eq_some_iff, real_pow_pos, hb, hb.ne', hv.1, hv.1.ne']
    exact Or.inl (by nlinarith [sq_nonneg (Real.sin (1 + x))])
  · have hb : 0 < Real.cot 1 := by
      simpa [Real.cot_eq_cos_div_sin] using div_pos cos_one_positive sin_one_positive
    real_defined [r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, ratioSample, E, negativeWrittenScale,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update, evalArgumentsWithPowers,
      Expr.args, intValue?_eq_some_iff, half_not_int_real, substitutedValueAtWithPowers, PowerExtension.realWithHeads, hb, hb.ne',
      show ¬ 0 < -Real.cot 1 from not_lt_of_ge (neg_nonpos.mpr hb.le)]

/-- With written scale `f=-1` and `m=1/2`, the positive trigonometric source is sent to the negative axis of the residual power. -/
theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution_not_holds_real :
    ¬ rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.heads .real := by
  intro h
  let E := negativeWrittenScale ℝ
  have hE : E.Admits HeadSemantics.real rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.heads := by
    intro head hh; simp [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.heads] at hh
  have hm := (h.2 E hE)
  let r := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution
  change r.HoldsOnDomain _ _ _ _ r.body at hm
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl ratioSample (0 : ℝ) ?_ ?_
    (r.integrals[0]) (by simp [r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution]) ?_ hm
  · have K := PowerDerivativeLaws.realWithHeads E
    norm_num [Complex.cpow_neg_one, K.pow_neg_one, r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, ratioSample, E, negativeWrittenScale,
      ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.fnDefined,
      PowerExtension.realWithHeads, intValue?_eq_some_iff, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
  · filter_upwards [ratio_real_source] with x hv
    have hb : 0 < Real.tan (1 + x) := by
      simpa [Real.tan_eq_sin_div_cos] using div_pos hv.1 hv.2
    real_defined [r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, ratioSample, E, negativeWrittenScale,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update, PowerExtension.realWithHeads, real_powDefined_iff,
      intValue?_eq_some_iff, real_pow_pos, hb, hb.ne', hv.2, hv.2.ne']
    exact Or.inl (by nlinarith [sq_nonneg (Real.cos (1 + x))])
  · have hb : 0 < Real.tan 1 := by
      simpa [Real.tan_eq_sin_div_cos] using div_pos sin_one_positive cos_one_positive
    real_defined [r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, ratioSample, E, negativeWrittenScale,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update, evalArgumentsWithPowers,
      Expr.args, intValue?_eq_some_iff, half_not_int_real, substitutedValueAtWithPowers, PowerExtension.realWithHeads, hb, hb.ne',
      show ¬ 0 < -Real.tan 1 from not_lt_of_ge (neg_nonpos.mpr hb.le)]

private theorem ratio_complex_source (F : ℂ → ℂ) (hF : ContinuousAt F 1) (h : F 1 ∈ Complex.slitPlane) :
    ∀ᶠ x : ℂ in 𝓝 0, F (1 + x) ∈ Complex.slitPlane :=
  (((show ContinuousAt (fun x : ℂ => 1 + x) 0 from continuous_const.continuousAt.add continuous_id.continuousAt)
    : Tendsto _ _ _).eventually (by simpa using hF.eventually (Complex.isOpen_slitPlane.mem_nhds h)))

private theorem of_real_sin_one : Complex.sin 1 = (Real.sin 1 : ℂ) := by rw [Complex.ofReal_sin, Complex.ofReal_one]
private theorem of_real_cos_one : Complex.cos 1 = (Real.cos 1 : ℂ) := by rw [Complex.ofReal_cos, Complex.ofReal_one]

private theorem half_not_int_complex (j : ℤ) : (1 / 2 : ℂ) ≠ j := by
  intro h
  have h' : (1 / 2 : ℝ) = (j : ℝ) := by
    have hr := congrArg Complex.re h
    norm_num [Complex.div_re, Complex.normSq_apply] at hr ⊢
    exact hr
  have hm : (2 : ℝ) * j = 1 := by linarith
  have : (2 : ℤ) * j = 1 := by exact_mod_cast hm
  omega

/-- With written scale `f=-1` and `m=1/2`, the positive trigonometric source is sent to the negative axis of the residual power. -/
theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution_not_holds_complex :
    ¬ rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.heads .complex := by
  intro h
  let E := negativeWrittenScale ℂ
  have hE : E.Admits HeadSemantics.complex rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.heads := by
    intro head hh; simp [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.heads] at hh
  have hm := (h.2 E hE).2.2
  let r := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution
  change r.HoldsOnDomain _ _ _ _ r.body at hm
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl ratioSample (0 : ℂ) ?_ ?_
    (r.integrals[0]) (by simp [r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution]) ?_ hm
  · have K := PowerDerivativeLaws.complexWithHeads E
    norm_num [Complex.cpow_neg_one, K.pow_neg_one, r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, ratioSample, E, negativeWrittenScale,
      ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.fnDefined,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
  · let g := fun z : ℂ => Complex.cos z / Complex.sin z
    have hq : ContinuousAt g 1 := Complex.continuous_cos.continuousAt.div Complex.continuous_sin.continuousAt
      (show Complex.sin 1 ≠ 0 by rw [of_real_sin_one]; exact_mod_cast sin_one_positive.ne')
    have hq0 : g 1 ∈ Complex.slitPlane := by
      dsimp [g]
      rw [of_real_cos_one, of_real_sin_one, ← Complex.ofReal_div]
      exact Complex.ofReal_mem_slitPlane.2 (div_pos cos_one_positive sin_one_positive)
    have hP : ∀ᶠ x : ℂ in 𝓝 0, 1 + Complex.sin (1 + x) ^ 2 + Complex.sin (1 + x) ^ 4 ∈ Complex.slitPlane := by
      apply ratio_complex_source (fun z => 1 + Complex.sin z ^ 2 + Complex.sin z ^ 4)
      · fun_prop
      · rw [of_real_sin_one, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
          ← Complex.ofReal_add, ← Complex.ofReal_add]
        exact Complex.ofReal_mem_slitPlane.2 (by positivity)
    have hb0 : Complex.sin 1 ∈ Complex.slitPlane := by
      rw [of_real_sin_one]; exact Complex.ofReal_mem_slitPlane.2 sin_one_positive
    filter_upwards [ratio_complex_source _ hq hq0, ratio_complex_source _ Complex.continuous_sin.continuousAt hb0, hP] with x hq hb hp
    change Complex.cos (1 + x) / Complex.sin (1 + x) ∈ Complex.slitPlane at hq
    have hb0 := Complex.slitPlane_ne_zero hb
    norm_num [r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, ratioSample, HasValueOffCuts, evalWithPowers, Function.update,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      PowerExtension.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith,
      Expr.varList, Expr.closed, PrincipalDomain.complex, intValue?_eq_some_iff, Complex.cot_eq_cos_div_sin, hb, hb0, hq, hp]
  · change ¬ HasValueOffCuts _ _ _ _ (Function.update ratioSample "x" (substitutedValueAtWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ratioSample r.substs r.x "I1" 0)) _
    have K := PowerDerivativeLaws.complexWithHeads E
    rw [show substitutedValueAtWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) ratioSample r.substs r.x "I1" 0 =
      -((Real.cos 1 / Real.sin 1 : ℝ) : ℂ) by
      norm_num [Complex.cpow_neg_one, K.pow_neg_one, r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, ratioSample, E, negativeWrittenScale, substitutedValueAtWithPowers,
        Function.update, evalWithPowers, evalArgumentsWithPowers, Expr.args, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, Complex.cot_eq_cos_div_sin, Complex.cpow_neg_one]]
    have ht := div_pos cos_one_positive sin_one_positive
    have hqr : (Complex.cos 1 / Complex.sin 1).re = Real.cos 1 / Real.sin 1 := by
      rw [of_real_cos_one, of_real_sin_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hqi : (Complex.cos 1 / Complex.sin 1).im = 0 := by
      rw [of_real_cos_one, of_real_sin_one, ← Complex.ofReal_div, Complex.ofReal_im]
    norm_num [r, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, ratioSample, HasValueOffCuts, Function.update, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
      PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, half_not_int_complex,
      Complex.mem_slitPlane_iff, hqr, hqi, not_lt_of_ge ht.le, ht.ne']

/-- With written scale `f=-1` and `m=1/2`, the positive trigonometric source is sent to the negative axis of the residual power. -/
theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution_not_holds_complex :
    ¬ rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.heads .complex := by
  intro h
  let E := negativeWrittenScale ℂ
  have hE : E.Admits HeadSemantics.complex rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.heads := by
    intro head hh; simp [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.heads] at hh
  have hm := (h.2 E hE).2.2
  let r := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution
  change r.HoldsOnDomain _ _ _ _ r.body at hm
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl ratioSample (0 : ℂ) ?_ ?_
    (r.integrals[0]) (by simp [r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution]) ?_ hm
  · have K := PowerDerivativeLaws.complexWithHeads E
    norm_num [Complex.cpow_neg_one, K.pow_neg_one, r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, ratioSample, E, negativeWrittenScale,
      ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.fnDefined,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
  · let g := fun z : ℂ => Complex.sin z / Complex.cos z
    have hq : ContinuousAt g 1 := Complex.continuous_sin.continuousAt.div Complex.continuous_cos.continuousAt
      (show Complex.cos 1 ≠ 0 by rw [of_real_cos_one]; exact_mod_cast cos_one_positive.ne')
    have hq0 : g 1 ∈ Complex.slitPlane := by
      dsimp [g]
      rw [of_real_sin_one, of_real_cos_one, ← Complex.ofReal_div]
      exact Complex.ofReal_mem_slitPlane.2 (div_pos sin_one_positive cos_one_positive)
    have hP : ∀ᶠ x : ℂ in 𝓝 0, 1 + Complex.cos (1 + x) ^ 2 + Complex.cos (1 + x) ^ 4 ∈ Complex.slitPlane := by
      apply ratio_complex_source (fun z => 1 + Complex.cos z ^ 2 + Complex.cos z ^ 4)
      · fun_prop
      · rw [of_real_cos_one, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
          ← Complex.ofReal_add, ← Complex.ofReal_add]
        exact Complex.ofReal_mem_slitPlane.2 (by positivity)
    have hb0 : Complex.cos 1 ∈ Complex.slitPlane := by
      rw [of_real_cos_one]; exact Complex.ofReal_mem_slitPlane.2 cos_one_positive
    filter_upwards [ratio_complex_source _ hq hq0, ratio_complex_source _ Complex.continuous_cos.continuousAt hb0, hP] with x hq hb hp
    change Complex.sin (1 + x) / Complex.cos (1 + x) ∈ Complex.slitPlane at hq
    have hb0 := Complex.slitPlane_ne_zero hb
    norm_num [r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, ratioSample, HasValueOffCuts, evalWithPowers, Function.update,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      PowerExtension.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith,
      Expr.varList, Expr.closed, PrincipalDomain.complex, intValue?_eq_some_iff, Complex.tan_eq_sin_div_cos, hb, hb0, hq, hp]
  · change ¬ HasValueOffCuts _ _ _ _ (Function.update ratioSample "x" (substitutedValueAtWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ratioSample r.substs r.x "I1" 0)) _
    have K := PowerDerivativeLaws.complexWithHeads E
    rw [show substitutedValueAtWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) ratioSample r.substs r.x "I1" 0 =
      -((Real.sin 1 / Real.cos 1 : ℝ) : ℂ) by
      norm_num [Complex.cpow_neg_one, K.pow_neg_one, r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, ratioSample, E, negativeWrittenScale, substitutedValueAtWithPowers,
        Function.update, evalWithPowers, evalArgumentsWithPowers, Expr.args, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, Complex.tan_eq_sin_div_cos, Complex.cpow_neg_one]]
    have ht := div_pos sin_one_positive cos_one_positive
    have hqr : (Complex.sin 1 / Complex.cos 1).re = Real.sin 1 / Real.cos 1 := by
      rw [of_real_sin_one, of_real_cos_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hqi : (Complex.sin 1 / Complex.cos 1).im = 0 := by
      rw [of_real_sin_one, of_real_cos_one, ← Complex.ofReal_div, Complex.ofReal_im]
    norm_num [r, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, ratioSample, HasValueOffCuts, Function.update, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
      PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, half_not_int_complex,
      Complex.mem_slitPlane_iff, hqr, hqi, not_lt_of_ge ht.le, ht.ne']

/-- Keep the source, using the unscaled tangent or cotangent as the integration coordinate. -/
def rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate : CalculusRule :=
  { rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution with
    id := "integration.rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      .int (.var "p"), .ne (.var "e") (.int 0)]
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 1) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.int 1) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.int 1) (.int 2)) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.int 1) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1))) (.int (-1)))))]
    substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.int 1) (.int (-1)))))] }

noncomputable def rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate.heads : List HeadSemantics := []

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate_holds_real :
    rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate.heads], fun E _ env hc t hF => ?_⟩
  let U : HeadInterpretation ℝ := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  let w := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale
  have hconds : ∀ c ∈ w.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation U)
      (PowerExtension.realWithHeads U) env c := by
    have hh := hc
    simp [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate, w, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate] at hh ⊢
    obtain ⟨hn2, hn, hp, he⟩ := hh
    refine ⟨?_, hn2, hn, hp, he, Or.inr ?_⟩ <;>
      norm_num [U, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation]
  have h := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_holds_real.2 U (by intro head hh; simp [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.heads] at hh)
  have h := h env hconds t hF
  simpa [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate, w, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate,
    U, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, Function.update] using h

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate_holds_complex :
    rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate.heads], fun E _ env hc t hF => ?_⟩
  let U : HeadInterpretation ℂ := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  let w := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale
  have hconds : ∀ c ∈ w.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation U)
      (PowerExtension.complexWithHeads U) env c := by
    have hh := hc
    simp [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate, w, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate] at hh ⊢
    obtain ⟨hn2, hn, hp, he⟩ := hh
    refine ⟨?_, hn2, hn, hp, he, Or.inr ?_⟩ <;>
      norm_num [U, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation]
  have h := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_holds_of_laws (PowerDerivativeLaws.complexWithHeads U)
    (TrigAndExpLaws.complexWithHeads U) (Toolkit.PowerAlgebraLaws.complex_with_heads U) (PositiveFactor.complexWithHeads U)
  have h := h env hconds t hF
  simpa [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithUnitCoordinate, w, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate,
    U, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, Function.update] using h

/-- Keep the source, using the unscaled tangent or cotangent as the integration coordinate. -/
def rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate : CalculusRule :=
  { rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution with
    id := "integration.rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      .int (.var "p"), .ne (.var "e") (.int 0)]
    result := (.app2 .mul (.app2 .mul (.pow (.int 1) (.app2 .add (.var "m") (.int 1))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.int 1) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.int 1) (.int 2)) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.int 1) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1))) (.int (-1)))))]
    substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.int 1) (.int (-1)))))] }

noncomputable def rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate.heads : List HeadSemantics := []

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate_holds_real :
    rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate.heads], fun E _ env hc t hF => ?_⟩
  let U : HeadInterpretation ℝ := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  let w := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale
  have hconds : ∀ c ∈ w.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation U)
      (PowerExtension.realWithHeads U) env c := by
    have hh := hc
    simp [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate, w, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate] at hh ⊢
    obtain ⟨hn2, hn, hp, he⟩ := hh
    refine ⟨?_, hn2, hn, hp, he, Or.inr ?_⟩ <;>
      norm_num [U, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation]
  have h := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_holds_real.2 U (by intro head hh; simp [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.heads] at hh)
  have h := h env hconds t hF
  simpa [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate, w, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate,
    U, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, Function.update] using h

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate_holds_complex :
    rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate.heads], fun E _ env hc t hF => ?_⟩
  let U : HeadInterpretation ℂ := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  let w := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale
  have hconds : ∀ c ∈ w.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation U)
      (PowerExtension.complexWithHeads U) env c := by
    have hh := hc
    simp [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate, w, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate] at hh ⊢
    obtain ⟨hn2, hn, hp, he⟩ := hh
    refine ⟨?_, hn2, hn, hp, he, Or.inr ?_⟩ <;>
      norm_num [U, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation]
  have h := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_holds_of_laws (PowerDerivativeLaws.complexWithHeads U)
    (TrigAndExpLaws.complexWithHeads U) (Toolkit.PowerAlgebraLaws.complex_with_heads U) (PositiveFactor.complexWithHeads U)
  have h := h env hconds t hF
  simpa [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithUnitCoordinate, w, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate,
    U, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, Function.update] using h

end OSR.Rubi
