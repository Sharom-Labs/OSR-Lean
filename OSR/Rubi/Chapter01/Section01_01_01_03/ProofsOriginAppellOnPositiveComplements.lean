module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsAppellOriginScaleOffItsCuts
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RealRule

@[expose] public noncomputable section

/-! # Appell's origin formula when both complements are positive

The nonintegral monomial order forces the source coordinate positive
when its scale is positive. Positive slopes of both normalized affine
factors then keep both Appell arguments negative on the entire written
source. Hence no additional points are excluded for the Appell head,
even when one of the binomial orders is a negative integer.

The lower-parameter condition, and the conditions allowing the two
constant scales to be split from their affine factors, are retained.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The same written formula on the positive monomial chart. -/
def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement : CalculusRule := { rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts with
  id := "integration.rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement"
  legacyId := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.legacyId
  offCutReal := []
  offCutComplex := []
  conditions := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions ++
    [.gt (.var "b") (.int 0),
      .nint (.var "m"),
      .gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
      .gt (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.heads := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads

/-- The same written formula on the positive monomial chart. -/
def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement : CalculusRule := { rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts with
  id := "integration.rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement"
  legacyId := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.legacyId
  offCutReal := []
  offCutComplex := []
  conditions := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions ++
    [.gt (.var "b") (.int 0),
      .nint (.var "m"),
      .gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
      .gt (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.heads := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement_holds_real :
    rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.heads .real := by
  refine ⟨appellF1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let K := PowerDerivativeLaws.realWithHeads E
  let H := AppellF1DerivativeLaws.real (l := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.heads)
    (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads]) hE
  have hOld : ∀ c ∈ rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers _ (PowerExtension.realWithHeads E) env c :=
    fun c h => hcs c (List.mem_append_left _ h)
  have hB := hcs (.gt (.var "b") (.int 0)) (List.mem_append_right _ (by simp))
  have hM := hcs (.nint (.var "m")) (List.mem_append_right _ (by simp))
  have hD := hcs (.gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0)) (List.mem_append_right _ (by simp))
  have hFq := hcs (.gt (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.int 0)) (List.mem_append_right _ (by simp))
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
    FieldInterpretation.toInt?_eq] at hB hM hD hFq
  have hb : 0 < env "b" := hB
  have hd : 0 < env "d" * (env "c")⁻¹ := hD.2
  have hf : 0 < env "f" * (env "e")⁻¹ := hFq.2
  refine OriginAppell.at_point K (PowerAlgebraLaws.real_with_heads E) H env hOld t hF (hF.mono fun v hv => ?_)
  change (_ ∧ _) ∧ _ at hv
  have hPow : (PowerExtension.realWithHeads E).powDefined (env "b" * v) (env "m") := by
    simpa [DefinedWithPowers, evalWithPowers, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate] using hv.1.1
  have hx : 0 < v := (mul_pos_iff_of_pos_left hb).1 (RealRule.pos_of_not_int (not_exists.mpr hM) hPow)
  simp [OriginAppell.firstArgument, OriginAppell.secondArgument, evalWithPowers, K.pow_neg_one]
  constructor
  · have h := mul_pos hd hx
    linarith [show env "d" * v * (env "c")⁻¹ = (env "d" * (env "c")⁻¹) * v by ring]
  · have h := mul_pos hf hx
    linarith [show env "f" * v * (env "e")⁻¹ = (env "f" * (env "e")⁻¹) * v by ring]

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement_holds_real :
    rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.heads .real :=
  rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement_holds_real

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement_instance_real :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "p" then -1 else 1
    (∀ c ∈ rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.body := by
  norm_num [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    PowerDerivativeLaws.real.pow_neg_one, Function.update, intValue?_eq_some_iff]
  intro j hj
  have h : (1 : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; linarith
  have hj' : (1 : ℤ) = 2 * j := by exact_mod_cast h
  omega

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement_instance_real :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "p" then -1 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement.body := by
  norm_num [rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnPositiveAppellArgumentsComplement, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    PowerDerivativeLaws.real.pow_neg_one, Function.update, intValue?_eq_some_iff]
  intro j hj
  have h : (1 : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; linarith
  have hj' : (1 : ℤ) = 2 * j := by exact_mod_cast h
  omega

end OSR.Rubi
