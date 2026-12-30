module

public import OSR.Rubi.Chapter03.Section03_05.ProofsLogarithmsByClippedAffineBranches
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.BranchCutOpenMap
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.JumpNoAntiderivative
import OSR.Toolkit.RepeatedEulerWitness

@[expose] public noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

def logRadicalCutSample (s : String) : ℂ := if s = "b" then 2 else if s = "d" then -5 else 1
private def cutAffine (z : ℂ) : ℂ := 2*z - 4

private theorem eventually_cut_sample_sqrt :
    ∀ᶠ z : ℂ in 𝓝 1, ComplexFunctions.sqrt (1+2*z+z^2) = 1+z := by
  have h : ContinuousAt (fun z : ℂ => (1+z).re) 1 := by fun_prop
  filter_upwards [h.eventually (Ioi_mem_nhds (show 0 < ((1:ℂ)+1).re by norm_num))] with z hz
  exact complex_functions_sqrt_eq_of_sq_eq hz (by ring)

private theorem cut_affine_log_discontinuous : ¬ ContinuousAt (Complex.log ∘ cutAffine) 1 := by
  apply Section01_01_01_01.not_continuousAt_log_of_neg_real_value
    (((hasStrictDerivAt_id (1 : ℂ)).const_mul 2).sub_const 4) <;> norm_num [cutAffine]

private theorem weighted_cut_affine_log_discontinuous (weighted : Bool) :
    ¬ ContinuousAt (fun z : ℂ => (if weighted then z else 1) * Complex.log (cutAffine z)) 1 := by
  cases weighted
  · simpa [Function.comp_def] using cut_affine_log_discontinuous
  · intro H
    apply cut_affine_log_discontinuous
    have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
    refine (H.div continuousAt_id h1).congr ?_
    filter_upwards [continuousAt_id.eventually_ne h1] with z hz
    change z * Complex.log (cutAffine z) / z = Complex.log (cutAffine z)
    exact mul_div_cancel_left₀ _ hz

/-- The written complex source includes a transverse logarithm cut. -/
theorem log_radical_written_complex_cut_has_no_primitive (weighted : Bool) :
    let p := foldSource weighted
    let E : HeadInterpretation ℂ := .none
    (CoverageReading.complex E).SourceAt p logRadicalCutSample 1 ∧
    ¬ ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 1, HasDerivAt F
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update logRadicalCutSample p.x z) p.body) z := by
  let p := foldSource weighted
  let E : HeadInterpretation ℂ := .none
  let U (z : ℂ) := -5+z+ComplexFunctions.sqrt (1+2*z+z^2)
  have hu : U =ᶠ[𝓝 1] cutAffine := eventually_cut_sample_sqrt.mono fun z hz => by
    simp only [U, cutAffine, hz]; ring
  have hn : ∀ᶠ z in 𝓝 1, U z ≠ 0 := by
    have h : ContinuousAt cutAffine 1 := by unfold cutAffine; fun_prop
    filter_upwards [hu, h.eventually_ne (show cutAffine 1 ≠ 0 by norm_num [cutAffine])] with z he hne
    exact he ▸ hne
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc
    cases weighted <;> simp [p, foldSource,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted] at hc
    · subst c
      norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        logRadicalCutSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, Complex.cpow_natCast, intValue?_eq_some_iff, PrincipalDomain.complex]
    · rcases hc with rfl | rfl | rfl <;>
        norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
          logRadicalCutSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          PowerExtension.complexWithHeads, Complex.cpow_natCast, intValue?_eq_some_iff, PrincipalDomain.complex]
  · filter_upwards [hn, euler_sample_complex (1) (by norm_num)] with z hz ⟨hv,hq,_⟩
    cases weighted <;> simp [CoverageReading.complex, E, p, foldSource,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction,
      HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, logRadicalCutSample, Function.update, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Complex.cpow_natCast, intValue?_eq_some_iff, U, hz, hv, hq]
  · rintro ⟨F, hF⟩
    apply no_antiderivative_of_not_continuousAt (weighted_cut_affine_log_discontinuous weighted)
    refine ⟨F, ?_⟩
    filter_upwards [hF, hu] with z hd hz
    cases weighted <;> simpa [E, p, foldSource,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction,
      evalWithPowers, logRadicalCutSample, Function.update, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_one,
      Complex.cpow_natCast, show -5 + z + ComplexFunctions.sqrt (1+2*z+z^2) = cutAffine z from hz] using hd

end OSR.Rubi
