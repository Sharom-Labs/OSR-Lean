module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_05.StatedRules003To004
public import OSR.Toolkit.ResultOnlyCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.ProofsRules003To004OfXInClosedForm
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def logAbsSample004 : String → ℝ := fun _ => -1

private theorem logAbsSample004_source (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi08_05Rule004CoshIntegralOverXClosedForm.heads) :
    (CoverageReading.real E).SourceAt rubi08_05Rule004CoshIntegralOverXClosedForm logAbsSample004 (-1) := by
  have hh := hE Heads.coshIntegral (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.coshIntegral] at hh
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, rubi08_05Rule004CoshIntegralOverXClosedForm, logAbsSample004, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    have he : E.headDefined ⟨"rubi1", "CoshIntegral"⟩ [-u] := (hh [-u]).2.2 (by linarith)
    real_defined [CoverageReading.real, rubi08_05Rule004CoshIntegralOverXClosedForm, logAbsSample004, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, he, hu, hu.ne,
      show 0 < -u by linarith]

/-- At `b=x=-1`, the source argument is positive but the result calls `log(-1)`. -/
theorem rubi08_05Rule004CoshIntegralOverXClosedForm_not_holds_real :
    ¬ rubi08_05Rule004CoshIntegralOverXClosedForm.HoldsForAllExponentsWithHeads rubi08_05Rule004CoshIntegralOverXClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hs := logAbsSample004_source E hE
  have hold := h.2 E hE
  change rubi08_05Rule004CoshIntegralOverXClosedForm.HoldsOnDomain _ _ _ _ rubi08_05Rule004CoshIntegralOverXClosedForm.body at hold
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_05Rule004CoshIntegralOverXClosedForm) rfl logAbsSample004 (-1) hs.1 hs.2 ?_ hold
  · real_defined [CoverageReading.real, rubi08_05Rule004CoshIntegralOverXClosedForm, logAbsSample004, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]

/-- Use the real logarithm of `|x|`, leaving the source and other result terms intact. -/
def rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs : CalculusRule :=
  { rubi08_05Rule004CoshIntegralOverXClosedForm with
    id := "integration.rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs"
    result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.var "b") (.var "x"))])))) (.app2 .mul (.head ⟨"nums1", "gamma"⟩ (.args [])) (.app1 .ln (.app1 .abs (.var "x"))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) }

noncomputable def rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs.heads : List HeadSemantics := rubi08_05Rule004CoshIntegralOverXClosedForm.heads

/-- Reflection across zero supplies the missing real half-line. -/
theorem rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs_holds_real :
    rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs.HoldsForAllExponentsWithHeads rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs.heads .real := by
  refine ⟨rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate_holds_real.1, fun E hE env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hnegOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hpneg (u : ℝ) : (PowerExtension.realWithHeads E).powDefined u (-1) ↔ u ≠ 0 := by
    refine ⟨fun h => K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr h), fun h => ?_⟩
    exact Or.inr ⟨h, -1, by norm_num⟩
  have hh := hE Heads.coshIntegral (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.coshIntegral] at hh
  have hprod : ∀ᶠ x : ℝ in 𝓝 t, 0 < env "b" * x := hF.mono fun x hx => by
    simp [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs, rubi08_05Rule004CoshIntegralOverXClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.args, evalArgumentsWithPowers,
      evalWithPowers, Function.update, K.pow_neg_one] at hx
    have he := hx.1
    exact (hh [env "b" * x]).2.1 he
  have cond (η : String → ℝ) (ηhc : ∀ c ∈ rubi08_05Rule004CoshIntegralOverXClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c)
      (hpos : 0 < η "b") : ∀ c ∈ rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
    simp [rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, rubi08_05Rule004CoshIntegralOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at ηhc ⊢
    tauto
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hprod.self_of_nhds)) with hb | hb
  · let ρ := Function.update env "b" (-env "b")
    let η := ρ
    have hpos : ∀ᶠ x in 𝓝 t, x < 0 := hprod.mono fun x hx => neg_of_mul_pos_right hx hb.le
    have ρc : ∀ c ∈ rubi08_05Rule004CoshIntegralOverXClosedForm.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
      simpa [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs, rubi08_05Rule004CoshIntegralOverXClosedForm, η, ρ, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hc
    have href : Filter.Tendsto (fun x : ℝ => -x) (𝓝 (-t)) (𝓝 t) := by
      simpa using (continuous_neg.continuousAt (x := -t)).tendsto
    have hsource : ∀ᶠ x in 𝓝 (-t), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update η "x" x) rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate.body := by
      have H := href.eventually hF
      simpa [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs, rubi08_05Rule004CoshIntegralOverXClosedForm, rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul] using H
    have h := rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate_holds_real.2 E hE η (cond η ρc (by simpa [η, ρ])) (-t) hsource
    have hdomain := (show Filter.Tendsto (fun x : ℝ => -x) (𝓝 t) (𝓝 (-t)) from continuous_neg.continuousAt.tendsto).eventually h.1
    refine ⟨?_, ?_⟩
    · filter_upwards [hdomain, hpos] with x hx hneg
      simpa [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs, rubi08_05Rule004CoshIntegralOverXClosedForm, rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        Function.update, mul_neg, neg_mul, abs_of_neg hneg] using hx
    · have hderiv := h.2.comp t (hasDerivAt_id' t).neg
      refine (hderiv.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs, rubi08_05Rule004CoshIntegralOverXClosedForm, rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
          evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul, Function.comp_def]
      · filter_upwards [hpos] with x hx
        simp [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs, rubi08_05Rule004CoshIntegralOverXClosedForm, rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, evalArgumentsWithPowers,
          Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update,
          mul_neg, neg_mul, abs_of_neg hx, Function.comp_def]
  · have hpos : ∀ᶠ x in 𝓝 t, 0 < x := hprod.mono fun x hx => pos_of_mul_pos_right hx hb.le
    have h := rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate_holds_real.2 E hE env (cond env hc hb) t hF
    refine ⟨?_, h.2.congr_of_eventuallyEq ?_⟩
    · filter_upwards [h.1, hpos] with x hx hp
      simpa [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs, rubi08_05Rule004CoshIntegralOverXClosedForm, rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hp] using hx
    · filter_upwards [hpos] with x hx
      simp [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs, rubi08_05Rule004CoshIntegralOverXClosedForm, rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hx]

/-- The absolute-log result covers every written source point, not just the positive half-line. -/
theorem rubi08_05Rule004CoshIntegralOverXClosedForm_covered_by_variants_real :
    rubi08_05Rule004CoshIntegralOverXClosedForm.CoveredByVariants
      rubi08_05Rule004CoshIntegralOverXClosedForm.heads [rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs] .real := by
  apply CalculusRule.covered_by_result_replacement_real _ _ rfl rfl
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi08_05Rule004CoshIntegralOverXClosedFormWithLogAbs_holds_real.1
  exact ⟨E, logAbsSample004, -1, hE, logAbsSample004_source E hE⟩

end OSR.Rubi
