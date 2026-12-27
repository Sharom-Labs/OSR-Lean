module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.ProofsRules005To007OfLinearInClosedForm
public import OSR.Toolkit.BranchCutLogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PowerSubstitution

@[expose] public section

/-!
# RUBI 7.3.1 #13 and #15 off the cut of their second logarithm

The integrand has no logarithm.  The rules hold where `2 c (d + e x)/((c d + e)(1 + c x))` is off
the
branch cut.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The argument of the second logarithm. -/
def Section07_03_03.shiftedLogarithmArgument (c d e x : 𝕜) : 𝕜 := 2 * c * (d + e * x) * ((c * d + e) * (1 + c * x))⁻¹

theorem Section07_03_03.add_ne_zero_and_sub_ne_zero_of_sq_sub_sq {c d e : 𝕜} (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0) :
    c * d + e ≠ 0 ∧ c * d - e ≠ 0 :=
  ⟨fun h' => h (by linear_combination (c * d - e) * h'),
    fun h' => h (by linear_combination (c * d + e) * h')⟩

theorem Section07_03_03.hasShiftedLogarithmValuesAt_real (E : HeadInterpretation ℝ) {c d e x : ℝ} (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0)
    (h1 : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (c * x)) (h2 : 0 < shiftedLogarithmArgument c d e x) :
    HasShiftedLogarithmValuesAt (FieldInterpretation.real.withHeadInterpretation E) {x | x < 1} c d e x := by
  have h1 : -1 < c * x ∧ c * x < 1 := h1
  have h3 : 0 < 2 * (1 + c * x)⁻¹ := mul_pos two_pos (inv_pos.2 (by linarith))
  rw [shiftedLogarithmArgument, mul_inv_rev] at h2
  exact ⟨add_ne_zero_and_sub_ne_zero_of_sq_sub_sq h, by linarith, ⟨h3, show _ < _ by linarith⟩, h2,
    show _ < _ by linarith⟩

theorem Section07_03_03.hasShiftedLogarithmValuesAt_complex (E : HeadInterpretation ℂ) {c d e x : ℂ} (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0)
    (h1 : (complexAwayFromLogCut E).fnDefined .arctanh (c * x)) (h2 : shiftedLogarithmArgument c d e x ∈ Complex.slitPlane) :
    HasShiftedLogarithmValuesAt (complexAwayFromLogCut E) Heads.polyLogPlane c d e x := by
  have h1 : 1 + c * x ∈ Complex.slitPlane ∧ 1 - c * x ∈ Complex.slitPlane := h1
  have h3 : 2 * (1 + c * x)⁻¹ ∈ Complex.slitPlane := by
    have h3 := Complex.mem_slitPlane_iff.1 (inv_mem_slitPlane h1.1)
    exact Complex.mem_slitPlane_iff.2 (h3.imp (fun h => by simpa using h) fun h => by simpa using h)
  have hp : ∀ z ∈ Complex.slitPlane, 1 + -z ∈ Heads.polyLogPlane := fun z hz =>
    by simpa [sub_eq_add_neg] using one_sub_mem_polyLogPlane (E := E) z hz
  rw [shiftedLogarithmArgument, mul_inv_rev] at h2
  exact ⟨add_ne_zero_and_sub_ne_zero_of_sq_sub_sq h, Complex.slitPlane_ne_zero h1.1, ⟨h3, hp _ h3⟩, h2, hp _ h2⟩

/-- With one point the rules over ℝ keep an interval: the argument is positive for `c x` near 1. -/
theorem Section07_03_03.exists_eventually_shiftedLogarithmArgument_pos {c d e : ℝ} (hc : c ≠ 0) (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0) :
    ∃ s, ∀ᶠ v in 𝓝 s, (-1 < c * v ∧ c * v < 1) ∧ d + e * v ≠ 0 ∧ 0 < shiftedLogarithmArgument c d e v := by
  have h0 := (add_ne_zero_and_sub_ne_zero_of_sq_sub_sq h).1
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, 0 < (c * d + e - e * δ) * (c * d + e) := by
    refine (Continuous.tendsto (by fun_prop) 0).eventually (lt_mem_nhds ?_)
    simpa using mul_self_pos.2 h0
  have h1' : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨δ, h2, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h1').exists
  have h5 : c * ((1 - δ) / c) = 1 - δ := mul_div_cancel₀ _ hc
  have h6 : 0 < shiftedLogarithmArgument c d e ((1 - δ) / c) := by
    have : shiftedLogarithmArgument c d e ((1 - δ) / c) =
        2 * ((c * d + e - e * δ) * (c * d + e)) * ((c * d + e) ^ 2 * (2 - δ))⁻¹ := by
      have h7 : (2 : ℝ) - δ ≠ 0 := by linarith
      rw [shiftedLogarithmArgument, h5, show 1 + (1 - δ) = 2 - δ by ring]
      field_simp
      ring
    rw [this]
    exact mul_pos (mul_pos two_pos h2) (inv_pos.2 (mul_pos (by positivity) (by linarith)))
  have h8 : ContinuousAt (fun v => shiftedLogarithmArgument c d e v) ((1 - δ) / c) := by
    have : (c * d + e) * (1 + c * ((1 - δ) / c)) ≠ 0 := mul_ne_zero h0 (by rw [h5]; linarith)
    unfold shiftedLogarithmArgument
    fun_prop (disch := assumption)
  have h9 : Tendsto (fun v => c * v) (𝓝 ((1 - δ) / c)) (𝓝 (1 - δ)) := by
    have h9 := ((hasDerivAt_id' ((1 - δ) / c)).const_mul c).continuousAt.tendsto
    simpa only [h5] using h9
  refine ⟨(1 - δ) / c, ?_⟩
  filter_upwards [h8.eventually (lt_mem_nhds h6), h9.eventually (Ioo_mem_nhds
    (show -1 < 1 - δ by linarith) (show 1 - δ < 1 by linarith))] with v hv hv'
  refine ⟨hv', fun h => hv.ne' ?_, hv⟩
  simp [shiftedLogarithmArgument, h]

/-- The set left out over ℂ is thin. -/
theorem Section07_03_03.hasNonzeroDerivativeNear_shiftedLogarithmArgument {c d e t : ℂ} (hc : c ≠ 0) (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0)
    (ht : ∀ᶠ v in 𝓝 t, 1 + c * v ≠ 0) : HasNonzeroDerivativeNear t fun v => shiftedLogarithmArgument c d e v := by
  obtain ⟨h1, h2⟩ := add_ne_zero_and_sub_ne_zero_of_sq_sub_sq h
  refine ((HasNonzeroDerivativeNear.mul_inv_linear (a := d) (b := e) (c := 1) (d := c) (by
    intro h; exact h2 (by linear_combination -h)) ht).const_mul (c := 2 * c * (c * d + e)⁻¹)
    (by simp [hc, h1])).congr fun v => ?_
  rw [shiftedLogarithmArgument, mul_inv]
  ring

theorem rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm_branch_cuts_cover_real (E : HeadInterpretation ℝ) : BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
    rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.conditions rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.body rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  have h := hcs _ (List.mem_cons_self (l := rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.conditions.tail))
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
  obtain ⟨s, hs⟩ := Section07_03_03.exists_eventually_shiftedLogarithmArgument_pos (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm])) h
  refine ⟨s, hs.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, hv.2.1, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    exact ⟨⟨hv.1, .inl ⟨2, by norm_num, fun h => absurd h (by norm_num)⟩⟩, .inl ⟨-1, by norm_num⟩⟩
  · have h1 := hv.2.2
    simp [Section07_03_03.shiftedLogarithmArgument] at h1
    simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, evalWithPowers, K.pow_neg_one]
    exact ⟨.inl ⟨(Section07_03_03.add_ne_zero_and_sub_ne_zero_of_sq_sub_sq h).1, fun h => by linarith [hv.1.1]⟩, h1⟩

/-- RUBI 7.3.1 #13 over ℝ, where the argument of its second logarithm is positive. -/
theorem rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.heads rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => ⟨rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm_branch_cuts_cover_real E, show AntiderivativeHoldsForAllExponents _ _ "x"
      rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.conditions (undefinedOnBranchCutsOf rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.body rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.offCutReal) rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.result from antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real
    fun env hcs t hF => by
      have K := PowerDerivativeLaws.realWithHeads E
      refine rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm_result_hasDerivAt_integrand K (inverseFunctionDerivativeLaws_realWithHeads E) (PolyLogDerivativeLaws.real hE)
        (fun z hz => ⟨(show 0 < z from hz).ne', Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)
        (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm])) (ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm]))
        (hF.mono fun v hv => hv.1) (hF.mono fun v hv => ?_)
      have h := hcs _ (List.mem_cons_self (l := rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.conditions.tail))
      have h1 := (hv.2 _ (List.mem_singleton.2 rfl)).2
      have h2 := hv.1
      simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one] at h h1 h2
      exact Section07_03_03.hasShiftedLogarithmValuesAt_real E h h2.1 (by simpa [Section07_03_03.shiftedLogarithmArgument] using h1)⟩⟩

/-- RUBI 7.3.1 #13 over ℂ, off the cut of its second logarithm. -/
theorem rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.heads rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) polyLog_allHeadsHaveMeaning_complex (fun E _ =>
    branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      have h := hcs _ (List.mem_cons_self (l := rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.conditions.tail))
      have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm])
      simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      have h1 : ∀ᶠ v in 𝓝 t, 1 + env "c" * v ≠ 0 := hF.mono fun v hv => by
        simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, evalWithPowers] at hv
        exact Complex.slitPlane_ne_zero hv.1.1
      refine ⟨h1.mono fun v hv => ?_, (Section07_03_03.hasNonzeroDerivativeNear_shiftedLogarithmArgument hc h h1).congr fun v => ?_⟩
      · simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, evalWithPowers, hv, (Section07_03_03.add_ne_zero_and_sub_ne_zero_of_sq_sub_sq h).1]
      · simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, evalWithPowers, K.pow_neg_one, Section07_03_03.shiftedLogarithmArgument])
    fun E hE env hcs t hF h => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      refine rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm_result_hasDerivAt_integrand K (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (PolyLogDerivativeLaws.complex_away_from_log_cut hE)
        (fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩)
        (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm])) (ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm])) hF
        ((hF.and h).mono fun v hv => ?_)
      have h0 := hcs _ (List.mem_cons_self (l := rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.conditions.tail))
      have h1 := hv.2 _ (List.mem_singleton.2 rfl)
      have h2 := hv.1
      simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one] at h0 h1 h2
      exact Section07_03_03.hasShiftedLogarithmValuesAt_complex E h0 h2.1 (by simpa [Section07_03_03.shiftedLogarithmArgument] using h1)

theorem rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm_branch_cuts_cover_real (E : HeadInterpretation ℝ) : BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
    rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.conditions rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.body rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  have h := hcs _ (List.mem_cons_self (l := rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.conditions.tail))
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
  obtain ⟨s, hs⟩ := Section07_03_03.exists_eventually_shiftedLogarithmArgument_pos (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm])) h
  refine ⟨s, hs.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, hv.2.1, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    exact ⟨⟨hv.1, .inl ⟨3, by norm_num, fun h => absurd h (by norm_num)⟩⟩, .inl ⟨-1, by norm_num⟩⟩
  · have h1 := hv.2.2
    simp [Section07_03_03.shiftedLogarithmArgument] at h1
    simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, evalWithPowers, K.pow_neg_one]
    exact ⟨.inl ⟨(Section07_03_03.add_ne_zero_and_sub_ne_zero_of_sq_sub_sq h).1, fun h => by linarith [hv.1.1]⟩, h1⟩

/-- RUBI 7.3.1 #15 over ℝ, where the argument of its second logarithm is positive. -/
theorem rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.heads rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => ⟨rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm_branch_cuts_cover_real E, show AntiderivativeHoldsForAllExponents _ _ "x"
      rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.conditions (undefinedOnBranchCutsOf rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.body rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.offCutReal) rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.result from antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real
    fun env hcs t hF => by
      have K := PowerDerivativeLaws.realWithHeads E
      refine rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm_result_hasDerivAt_integrand K (inverseFunctionDerivativeLaws_realWithHeads E) (PolyLogDerivativeLaws.real hE)
        (fun z hz => ⟨(show 0 < z from hz).ne', Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)
        (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm])) (ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm]))
        (hF.mono fun v hv => hv.1) (hF.mono fun v hv => ?_)
      have h := hcs _ (List.mem_cons_self (l := rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.conditions.tail))
      have h1 := (hv.2 _ (List.mem_singleton.2 rfl)).2
      have h2 := hv.1
      simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one] at h h1 h2
      exact Section07_03_03.hasShiftedLogarithmValuesAt_real E h h2.1 (by simpa [Section07_03_03.shiftedLogarithmArgument] using h1)⟩⟩

/-- RUBI 7.3.1 #15 over ℂ, off the cut of its second logarithm. -/
theorem rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.heads rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) polyLog_allHeadsHaveMeaning_complex (fun E _ =>
    branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      have h := hcs _ (List.mem_cons_self (l := rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.conditions.tail))
      have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm])
      simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      have h1 : ∀ᶠ v in 𝓝 t, 1 + env "c" * v ≠ 0 := hF.mono fun v hv => by
        simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, evalWithPowers] at hv
        exact Complex.slitPlane_ne_zero hv.1.1
      refine ⟨h1.mono fun v hv => ?_, (Section07_03_03.hasNonzeroDerivativeNear_shiftedLogarithmArgument hc h h1).congr fun v => ?_⟩
      · simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, evalWithPowers, hv, (Section07_03_03.add_ne_zero_and_sub_ne_zero_of_sq_sub_sq h).1]
      · simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, evalWithPowers, K.pow_neg_one, Section07_03_03.shiftedLogarithmArgument])
    fun E hE env hcs t hF h => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      refine rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm_result_hasDerivAt_integrand K (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (PolyLogDerivativeLaws.complex_away_from_log_cut hE)
        (fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩)
        (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm])) (ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm])) hF
        ((hF.and h).mono fun v hv => ?_)
      have h0 := hcs _ (List.mem_cons_self (l := rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.conditions.tail))
      have h1 := hv.2 _ (List.mem_singleton.2 rfl)
      have h2 := hv.1
      simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one] at h0 h1 h2
      exact Section07_03_03.hasShiftedLogarithmValuesAt_complex E h0 h2.1 (by simpa [Section07_03_03.shiftedLogarithmArgument] using h1)

end OSR.Rubi
