module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules018To019
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def integerSplit (E : HeadInterpretation ℝ) : HeadInterpretation ℝ :=
  { E with fn := fun _ _ => 0, fnDefined := fun _ _ => True }

private theorem integerSplit_admits {E : HeadInterpretation ℝ}
    {sel : HeadSemantics → Option (HeadMeaning ℝ)} {hs : List HeadSemantics}
    (h : E.Admits sel hs) : (integerSplit E).Admits sel hs := by
  intro head hh m hm
  have hg := h head hh m hm
  cases m <;> exact hg

private def mixedSample (s : String) : ℝ :=
  if s = "e" then Real.pi / 4 else if s = "m" then -1 else 1

private theorem positive_midquarter : ∀ᶠ x : ℝ in 𝓝 0,
    0 < Real.sin (Real.pi / 4 + x) ∧ 0 < Real.cos (Real.pi / 4 + x) := by
  have hs : Continuous (fun x : ℝ => Real.sin (Real.pi / 4 + x)) := by fun_prop
  have hc : Continuous (fun x : ℝ => Real.cos (Real.pi / 4 + x)) := by fun_prop
  refine (hs.continuousAt.eventually (Ioi_mem_nhds ?_)).and (hc.continuousAt.eventually (Ioi_mem_nhds ?_)) <;>
    simp [Real.sin_pi_div_four, Real.cos_pi_div_four]

local macro "mixed_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, mixedSample, integerSplit, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Real.rpow_neg_one, Real.rpow_zero, Real.rpow_one, Function.update, intValue?_eq_some_iff])

/-- At phase π/4 and order `m=-1`, the written conditions allow a positive source, but the prefactor divides by `m+1=0`. -/
theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm_not_holds_real :
    ¬ rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := integerSplit B
  have hD := h.2 E (integerSplit_admits hB)
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm) rfl mixedSample (0 : ℝ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> mixed_defined [E]
  · filter_upwards [positive_midquarter] with v hv
    mixed_defined [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm, hv.1.ne', hv.2.ne', hv.1, hv.2]
  · mixed_defined [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm, E]

/-- At phase π/4 and order `m=-1`, the written conditions allow a positive source, but the prefactor divides by `m+1=0`. -/
theorem rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm_not_holds_real :
    ¬ rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.heads .real := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := integerSplit B
  have hD := h.2 E (integerSplit_admits hB)
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm) rfl mixedSample (0 : ℝ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> mixed_defined [E]
  · filter_upwards [positive_midquarter] with v hv
    mixed_defined [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm, hv.1.ne', hv.2.ne', hv.1, hv.2]
  · mixed_defined [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm, E]

private theorem bad_gauss_order {a b z : ℝ} (ha : IsNonpositiveInteger a) :
    ¬ Hypergeometric2F1Domain (· < 1) a b (a + 1) z := by
  rintro (⟨h, hb, _⟩ | ⟨_, ha', _⟩)
  · have hab : a = b := add_right_cancel h
    exact hb (hab ▸ ha)
  · exact ha' ha

/-- The written Gauss head excludes every negative odd `m`, not just the explicit pole at `m=-1`. -/
theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm_order_necessary
    {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.heads)
    {env : String → ℝ}
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.result) :
    ¬ IsNonpositiveInteger ((1 + env "m") * (2 : ℝ)⁻¹) := by
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.heads]) hE
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, H.dom] at h
  intro ha
  apply bad_gauss_order ha
  convert h.2 using 1; ring

/-- The written Gauss head excludes every negative odd `m`, not just the explicit pole at `m=-1`. -/
theorem rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm_order_necessary
    {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.heads)
    {env : String → ℝ}
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.result) :
    ¬ IsNonpositiveInteger ((1 + env "m") * (2 : ℝ)⁻¹) := by
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.heads]) hE
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, H.dom] at h
  intro ha
  apply bad_gauss_order ha
  convert h.2 using 1; ring

end OSR.Rubi
