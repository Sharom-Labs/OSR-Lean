module

public import OSR.Rubi.Chapter05.Section05_01_06.ProofsCosineIntegralOfArccosOffArgumentCut
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ExcludedPoints -- shake: keep (the excluded-expression witness is proved with this theorem)

import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem positive_shifted_arccos_chart {a b d : ℝ} (hb : b ≠ 0) (hd : 0 < d) (hs : -(a / b) < Real.pi) :
    ∃ x : ℝ, ∀ᶠ v in 𝓝 x, -1 < -1 + d * v ^ 2 ∧ -1 + d * v ^ 2 < 1 ∧
      0 < (a + b * Real.arccos (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) := by
  obtain ⟨y, hy, hπ⟩ := exists_between (max_lt Real.pi_pos hs)
  have hy0 := (le_max_left _ _).trans_lt hy
  have hys := (le_max_right _ _).trans_lt hy
  have hl : -1 < Real.cos y := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hy0.le, hπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hπ
  have hu : Real.cos y < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hy0.le, hπ.le⟩ hy0
  let x := √((Real.cos y + 1) / d)
  have hx : -1 + d * x ^ 2 = Real.cos y := by
    dsimp [x]
    rw [Real.sq_sqrt (div_nonneg (by linarith) hd.le)]
    field_simp
    ring
  have hg : Continuous (fun v : ℝ => -1 + d * v ^ 2) := by fun_prop
  have hf : Continuous (fun v : ℝ => (a + b * Real.arccos (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹)) := by fun_prop
  have hp : 0 < (a + b * Real.arccos (-1 + d * x ^ 2)) * (b⁻¹ * 2⁻¹) := by
    rw [hx, Real.arccos_cos hy0.le hπ.le]
    have h : (a + b * y) * (b⁻¹ * 2⁻¹) = (a / b + y) / 2 := by field_simp
    linarith
  exact ⟨x, (hg.continuousAt.eventually (lt_mem_nhds (show -1 < -1 + d * x ^ 2 by rw [hx]; exact hl))).and
    ((hg.continuousAt.eventually (gt_mem_nhds (show -1 + d * x ^ 2 < 1 by rw [hx]; exact hu))).and (hf.continuousAt.eventually (lt_mem_nhds hp)))⟩

/-- The real derivative of the written angle is needed on the interior. -/
def Section05_01_06.arccosRadicand : Expr := .app2 .add (.int 1) (.app2 .mul (.int (-1))
  (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))

/-- The maximum of the real angle is π, so a positive cosine-integral argument exists exactly
when `a/b > -π` (with `b ≠ 0`, `d > 0`). -/
def Section05_01_06.arccosShiftBound : Condition := .gt
  (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.const .pi))

/-- Replace the global sign of `a/b` by the exact nonempty real chart. -/
def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart : CalculusRule := { rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut with
  id := "integration.rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:16"
  offCutComplex := []
  offCutReal := [Section05_01_06.arccosRadicand, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := [.ne (.var "b") (.int 0), .gt (.var "d") (.int 0), Section05_01_06.arccosShiftBound] }

noncomputable def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads : List HeadSemantics :=
  rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads

theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart_holds_real :
    rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.HoldsForAllExponentsWithHeads rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads .real :=
  .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads,
    Heads.sinIntegral, Heads.cosIntegral], fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · intro env hc _
    let K := PowerDerivativeLaws.realWithHeads E
    simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart, Section05_01_06.arccosShiftBound, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_neg_one, K.pow_neg_one] at hc
    obtain ⟨hb, hd, hshift⟩ := hc
    have hs : -(env "a" / env "b") < Real.pi := by rw [div_eq_mul_inv]; linarith
    obtain ⟨x, hx⟩ := positive_shifted_arccos_chart hb hd hs
    refine ⟨x, hx.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · have hz : env "a" + env "b" * Real.arccos (-1 + env "d" * v ^ 2) ≠ 0 := left_ne_zero_of_mul hv.2.2.ne'
      simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, K.pow_two,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_neg_one, intValue_real_two,
        hv.1.le, hv.2.1.le, hz]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · change DefinedWithPowers _ _ (Function.update env "x" v) _ ∧ 0 < evalWithPowers _ _ (Function.update env "x" v) _
        have hr : 0 < 1 + -1 * (-1 + env "d" * v ^ 2) ^ 2 := by
          nlinarith [mul_pos (sub_pos.mpr hv.2.1) (show 0 < 1 + (-1 + env "d" * v ^ 2) by linarith [hv.1])]
        simpa [Section05_01_06.arccosRadicand, DefinedWithPowers, evalWithPowers, K.pow_two, intValue_real_two] using hr
      · change DefinedWithPowers _ _ (Function.update env "x" v) _ ∧ 0 < evalWithPowers _ _ (Function.update env "x" v) _
        simpa [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_two, intValue_real_neg_one,
          mul_inv_rev, hb, hv.1.le, hv.2.1.le] using hv.2.2
  · change AntiderivativeHoldsForAllExponents _ _ "x" rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.body rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.offCutReal) [.var "x"]) rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.result
    have hsi := Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads]))
    have hci := Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads]))
    have h := rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      hsi hci (fun _ => trivial) (cs := rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.conditions)
      (fun env hc => by
        simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
        exact ⟨hc.1, fun _ => hc.2.1.ne'⟩)
      (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)
    refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hc t hF => ?_
    have hd := antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.1 h env hc t
      (hF.mono fun v hv => by
        have q := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv.1
        exact ⟨(definedWithPowers_undefinedOnBranchCutsOf_real _ _).2
          ⟨q.1, fun e he => q.2 e (List.mem_cons_of_mem _ he)⟩, hv.2⟩)
    simp only [evalWithPowers_undefinedOnBranchCutsOf] at hd ⊢
    exact hd

/-- Replace the global sign of `a/b` by the exact nonempty real chart. -/
def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart : CalculusRule := { rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut with
  id := "integration.rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:25"
  offCutComplex := []
  offCutReal := [Section05_01_06.arccosRadicand, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := [.ne (.var "b") (.int 0), .gt (.var "d") (.int 0), Section05_01_06.arccosShiftBound] }

noncomputable def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads : List HeadSemantics :=
  rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads

theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart_holds_real :
    rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.HoldsForAllExponentsWithHeads rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads .real :=
  .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads,
    Heads.sinIntegral, Heads.cosIntegral], fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · intro env hc _
    let K := PowerDerivativeLaws.realWithHeads E
    simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart, Section05_01_06.arccosShiftBound, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_neg_one, K.pow_neg_one] at hc
    obtain ⟨hb, hd, hshift⟩ := hc
    have hs : -(env "a" / env "b") < Real.pi := by rw [div_eq_mul_inv]; linarith
    obtain ⟨x, hx⟩ := positive_shifted_arccos_chart hb hd hs
    refine ⟨x, hx.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · have hz : env "a" + env "b" * Real.arccos (-1 + env "d" * v ^ 2) ≠ 0 := left_ne_zero_of_mul hv.2.2.ne'
      simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, K.pow_two,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_neg_one, intValue_real_two,
        hv.1.le, hv.2.1.le, hz]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · change DefinedWithPowers _ _ (Function.update env "x" v) _ ∧ 0 < evalWithPowers _ _ (Function.update env "x" v) _
        have hr : 0 < 1 + -1 * (-1 + env "d" * v ^ 2) ^ 2 := by
          nlinarith [mul_pos (sub_pos.mpr hv.2.1) (show 0 < 1 + (-1 + env "d" * v ^ 2) by linarith [hv.1])]
        simpa [Section05_01_06.arccosRadicand, DefinedWithPowers, evalWithPowers, K.pow_two, intValue_real_two] using hr
      · change DefinedWithPowers _ _ (Function.update env "x" v) _ ∧ 0 < evalWithPowers _ _ (Function.update env "x" v) _
        simpa [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_two, intValue_real_neg_one,
          mul_inv_rev, hb, hv.1.le, hv.2.1.le] using hv.2.2
  · change AntiderivativeHoldsForAllExponents _ _ "x" rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.body rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.offCutReal) [.var "x"]) rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.result
    have hsi := Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads]))
    have hci := Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads]))
    have h := rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      hsi hci (fun _ => trivial) (cs := rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart.conditions)
      (fun env hc => by
        simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormOnRealCosIntegralChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
        exact ⟨hc.1, fun _ => hc.2.1.ne'⟩)
      (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)
    refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hc t hF => ?_
    have hd := antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.1 h env hc t
      (hF.mono fun v hv => by
        have q := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv.1
        exact ⟨(definedWithPowers_undefinedOnBranchCutsOf_real _ _).2
          ⟨q.1, fun e he => q.2 e (List.mem_cons_of_mem _ he)⟩, hv.2⟩)
    simp only [evalWithPowers_undefinedOnBranchCutsOf] at hd ⊢
    exact hd

end OSR.Rubi
