module

public import OSR.Rubi.Chapter03.Section03_03.ProofsLocallyConstantFactor
public import OSR.Rubi.Chapter03.Section03_03.ProofsQuadraticRootLeadingScale
public import OSR.Rubi.Chapter03.Section03_03.ProofsRealLogarithmsAtNegativeNormalizationScale
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.BranchCuts

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted
local notation "leading" => rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale

private theorem leadingSourceWitness : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
    E.Admits HeadSemantics.real [] ∧ (CoverageReading.real E).SourceAt written env t := by
  let env : String → ℝ := fun k => if k = "f" then -1 else 1
  refine ⟨.none, env, 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩
  · norm_num [env, CoverageReading.real, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one, intValue?_eq_some_iff]
  · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv
    change (1 : ℝ) < v at hv
    have hv0 : 0 < v := by linarith
    have hp : 0 < -1 + v ^ 2 := by nlinarith
    have hq : 0 < 1 + v := by linarith
    norm_num [CoverageReading.real, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting, env, Function.update,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads,
      PowerExtension.real, FieldInterpretation.withHeadInterpretation, Real.rpow_natCast,
      Real.rpow_neg_one, intValue?_eq_some_iff, Real.sqrt_ne_zero', hv0, hp, hq, hp.le, hq.le, hv0.ne']

private theorem leadingApplies {E : HeadInterpretation ℝ} {env : String → ℝ} {t : ℝ}
    (h : (CoverageReading.real E).SourceAt written env t) : (CoverageReading.real E).AppliesAt leading env t := by
  exact ⟨h.1, h.2⟩

private theorem leadingCovers (v : CalculusRule) (hx : v.x = (written).x)
    (hb : v.body = (written).body) (hi : v.independent = (written).independent) :
    CalculusRule.CoveredByVariants written [] [v, leading] .real := by
  refine ⟨by simp, ?_, leadingSourceWitness, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact ⟨hx, hb, hi⟩
    · exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨leading, by simp, leadingApplies h⟩

/-- The written nonpositive constant term permits a leading-coefficient normalization on the entire real source. -/
theorem rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants written [] [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting, leading] .real :=
  leadingCovers _ rfl rfl rfl

/-- The leading-coefficient case gives the same coverage when paired with the positive constant-term case. -/
theorem rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithPositiveWrittenScale_and_leading_cover_real :
    CalculusRule.CoveredByVariants written [] [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithPositiveWrittenScale, leading] .real :=
  leadingCovers _ rfl rfl rfl

end OSR.Rubi
