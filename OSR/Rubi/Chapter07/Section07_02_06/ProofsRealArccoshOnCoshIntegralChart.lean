module

public import OSR.Rubi.Chapter07.Section07_02_06.ProofsComplexArccoshOnCoshIntegralChart
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter07.Section07_02_06.ArccoshClosedFormCharts
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

private theorem positive_shifted_arcosh_chart {a b d : ℝ} (hb : b ≠ 0) (hd : 0 < d) :
    ∃ x : ℝ, ∀ᶠ v in 𝓝 x, 0 < d * v ^ 2 ∧
      0 < (a + b * Real.arcosh (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) := by
  let y : ℝ := |a / b| + 1
  have hy : 0 < y := by dsimp [y]; positivity
  have hc := Real.one_lt_cosh.mpr hy.ne'
  let x := √((Real.cosh y - 1) / d)
  have hx : d * x ^ 2 = Real.cosh y - 1 := by
    dsimp [x]
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hc.le) hd.le)]
    field_simp
  have hg : Continuous (fun v : ℝ => d * v ^ 2) := by fun_prop
  have hxpos : 0 < d * x ^ 2 := by rw [hx]; linarith
  have hInner : ContinuousAt (fun v : ℝ => 1 + d * v ^ 2) x := by fun_prop
  have hA : ContinuousAt (fun v : ℝ => Real.arcosh (1 + d * v ^ 2)) x := (Real.hasDerivAt_arcosh (show 1 < 1 + d * x ^ 2 by linarith)).continuousAt.comp_of_eq hInner rfl
  have hf := ((hA.const_mul b).const_add a).mul_const (b⁻¹ * 2⁻¹)
  have hpos : 0 < (a + b * Real.arcosh (1 + d * x ^ 2)) * (b⁻¹ * 2⁻¹) := by
    rw [hx, show 1 + (Real.cosh y - 1) = Real.cosh y by ring, Real.arcosh_cosh hy.le]
    have h : (a + b * y) * (b⁻¹ * 2⁻¹) = (a / b + y) / 2 := by field_simp
    rw [h]
    have := neg_abs_le (a / b)
    dsimp [y]
    linarith
  exact ⟨x, (hg.continuousAt.eventually (lt_mem_nhds hxpos)).and
    (hf.eventually (lt_mem_nhds hpos))⟩

def Section07_02_06.arcoshRadicand : Expr := .app2 .mul (.var "d") (.pow (.var "x") (.int 2))

def Section07_02_06.arcoshIntegralArgument : Expr := .app2 .mul (.app2 .add (.var "a")
  (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) Section07_02_06.arcoshRadicand))))
  (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))

private theorem arcosh_chart_near (E : HeadInterpretation ℝ) {env : String → ℝ} {t : ℝ}
    (h : ∀ᶠ v in 𝓝 t, ∀ e ∈ [Section07_02_06.arcoshRadicand, Section07_02_06.arcoshIntegralArgument],
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" v) e ∧
      0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" v) e) :
    (∀ᶠ v in 𝓝 t, 0 < env "d" * v ^ 2) ∧
      ∀ᶠ v in 𝓝 t, 0 < (env "a" + env "b" * Real.arcosh (1 + env "d" * v ^ 2)) * ((env "b")⁻¹ * 2⁻¹) := by
  let K := PowerDerivativeLaws.realWithHeads E
  constructor
  · exact h.mono fun _ hv => by simpa [Section07_02_06.arcoshRadicand, evalWithPowers, K.pow_two] using (hv Section07_02_06.arcoshRadicand (by simp)).2
  · exact h.mono fun _ hv => by
      simpa [Section07_02_06.arcoshIntegralArgument, Section07_02_06.arcoshRadicand, evalWithPowers, K.pow_neg_one, K.pow_two, mul_inv_rev,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_two] using
        (hv Section07_02_06.arcoshIntegralArgument (by simp)).2

/-- The real `CoshIntegral` argument need only be positive at the point. -/
def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart : CalculusRule := { rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart with
  id := "integration.rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8"
  offCutComplex := []
  offCutReal := [Section07_02_06.arcoshRadicand, Section07_02_06.arcoshIntegralArgument]
  conditions := [.ne (.var "b") (.int 0), .gt (.var "d") (.int 0)] }

noncomputable def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads : List HeadSemantics :=
  rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads

theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart_holds_real :
    rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.HoldsForAllExponentsWithHeads rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads .real :=
  .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads,
    Heads.sinhIntegral, Heads.coshIntegral], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
    obtain ⟨x, hx⟩ := positive_shifted_arcosh_chart (a := env "a") hc.1 hc.2
    let K := PowerDerivativeLaws.realWithHeads E
    refine ⟨x, hx.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · have hθ : 1 ≤ 1 + env "d" * v ^ 2 := by linarith [hv.1]
      have hz : env "a" + env "b" * Real.arcosh (1 + env "d" * v ^ 2) ≠ 0 := left_ne_zero_of_mul hv.2.ne'
      simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
        DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        intValue_real_two, intValue_real_neg_one, hθ, hz]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · change DefinedWithPowers _ _ (Function.update env "x" v) _ ∧ 0 < evalWithPowers _ _ (Function.update env "x" v) _
        simpa [Section07_02_06.arcoshRadicand, DefinedWithPowers, evalWithPowers, K.pow_two, intValue_real_two] using hv.1
      · change DefinedWithPowers _ _ (Function.update env "x" v) _ ∧ 0 < evalWithPowers _ _ (Function.update env "x" v) _
        simpa [Section07_02_06.arcoshIntegralArgument, Section07_02_06.arcoshRadicand, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_two, intValue_real_neg_one, mul_inv_rev, hc.1, hv.1.le] using hv.2
  · change AntiderivativeHoldsForAllExponents _ _ "x" rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.conditions
      (undefinedOnBranchCutsOf rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.body rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.offCutReal) rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.result
    intro env hc t hF
    simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
    have h := hF.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    have hBody := h.mono fun _ hv => hv.1
    have ⟨hpos, hD⟩ := arcosh_chart_near E (h.mono fun _ hv => hv.2)
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    have hShi := Section08_05.sinhIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
    have hChi := Section08_05.coshIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
    refine rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      hShi hChi (fun _ => trivial) env t hc.1 hc.2.ne' ?_ hD
    refine (hBody.and hpos).mono fun v ⟨hbv, hv⟩ => ⟨hbv, ?_⟩
    have hv0 : v ≠ 0 := fun e => hv.ne' (by simp [e])
    simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, hv0]

/-- The real `CoshIntegral` argument need only be positive at the point. -/
def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart : CalculusRule := { rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart with
  id := "integration.rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14"
  offCutComplex := []
  offCutReal := [Section07_02_06.arcoshRadicand, Section07_02_06.arcoshIntegralArgument]
  conditions := [.ne (.var "b") (.int 0), .gt (.var "d") (.int 0)] }

noncomputable def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads : List HeadSemantics :=
  rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart_holds_real :
    rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.HoldsForAllExponentsWithHeads rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads .real :=
  .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads,
    Heads.sinhIntegral, Heads.coshIntegral], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
    obtain ⟨x, hx⟩ := positive_shifted_arcosh_chart (a := env "a") hc.1 hc.2
    let K := PowerDerivativeLaws.realWithHeads E
    refine ⟨x, hx.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · have hθ : 1 ≤ 1 + env "d" * v ^ 2 := by linarith [hv.1]
      have hz : env "a" + env "b" * Real.arcosh (1 + env "d" * v ^ 2) ≠ 0 := left_ne_zero_of_mul hv.2.ne'
      simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
        DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        intValue_real_two, intValue_real_neg_one, hθ, hz]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · change DefinedWithPowers _ _ (Function.update env "x" v) _ ∧ 0 < evalWithPowers _ _ (Function.update env "x" v) _
        simpa [Section07_02_06.arcoshRadicand, DefinedWithPowers, evalWithPowers, K.pow_two, intValue_real_two] using hv.1
      · change DefinedWithPowers _ _ (Function.update env "x" v) _ ∧ 0 < evalWithPowers _ _ (Function.update env "x" v) _
        simpa [Section07_02_06.arcoshIntegralArgument, Section07_02_06.arcoshRadicand, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_two, intValue_real_neg_one, mul_inv_rev, hc.1, hv.1.le] using hv.2
  · change AntiderivativeHoldsForAllExponents _ _ "x" rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.conditions
      (undefinedOnBranchCutsOf rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.body rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.offCutReal) rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.result
    intro env hc t hF
    simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
    have h := hF.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    have hBody := h.mono fun _ hv => hv.1
    have ⟨hpos, hD⟩ := arcosh_chart_near E (h.mono fun _ hv => hv.2)
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    have hShi := Section08_05.sinhIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
    have hChi := Section08_05.coshIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnRealCoshIntegralChart.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
    refine rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      hShi hChi (fun _ => trivial) env t hc.1 hc.2.ne' ?_ hD
    refine (hBody.and hpos).mono fun v ⟨hbv, hv⟩ => ⟨hbv, ?_⟩
    have hv0 : v ≠ 0 := fun e => hv.ne' (by simp [e])
    simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, hv0]

end OSR.Rubi
