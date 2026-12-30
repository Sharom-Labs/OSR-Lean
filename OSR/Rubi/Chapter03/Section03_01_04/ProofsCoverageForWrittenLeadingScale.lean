module

public import OSR.Rubi.Chapter03.Section03_01_04.ProofsIntegralPolynomialScales
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsQuadraticPowerLeadingScale
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsRealLogarithmsAtNegativeNormalizationScale
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsRealQuadraticScaleSplit
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.BranchCuts

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted
local notation "leading" => rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale

private theorem leadingSourceWitness : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
    E.Admits HeadSemantics.real [] ∧ (CoverageReading.real E).SourceAt written env t := by
  let env : String → ℝ := fun k => if k = "d" then -1 else if k = "q" then 1 / 2 else if k = "m" then 2 else 1
  refine ⟨.none, env, 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩
  · norm_num [env, CoverageReading.real, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one, intValue?_eq_some_iff]
  · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv
    change (1 : ℝ) < v at hv
    have hv0 : 0 < v := by linarith
    have hp : 0 < -1 + v ^ 2 := by nlinarith
    have hq : 0 < 1 + v := by linarith
    norm_num [CoverageReading.real, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, env, Function.update,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads,
      PowerExtension.real, FieldInterpretation.withHeadInterpretation, Real.rpow_natCast,
      Real.rpow_neg_one, intValue?_eq_some_iff, Real.sqrt_ne_zero', hv0, hp, hq, hp.le, hq.le, hv0.ne']

private theorem leadingApplies {E : HeadInterpretation ℝ} {env : String → ℝ} {t : ℝ}
    (h : (CoverageReading.real E).SourceAt written env t) : (CoverageReading.real E).AppliesAt leading env t := by
  have hd := h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hq := h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, Real.rpow_neg_one, intValue?_eq_some_iff] at hq
  have hn : ∀ k : ℤ, env "q" ≠ k := by
    intro k hk
    obtain ⟨n, hn⟩ := hq
    have he : (1/2 : ℝ) = (↑(k-n) : ℝ) := by push_cast; rw [hk] at hn; linarith
    exact one_half_ne_int _ he
  refine ⟨?_, h.2⟩
  intro c hc
  simp only [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hd
  · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hn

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
theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants written [] [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, leading] .real :=
  leadingCovers _ rfl rfl rfl

/-- The leading-coefficient case gives the same coverage when paired with the defined split. -/
theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit_and_leading_cover_real :
    CalculusRule.CoveredByVariants written [] [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit, leading] .real :=
  leadingCovers _ rfl rfl rfl

/-- The leading-coefficient case gives the same coverage when paired with the constant-quadratic case. -/
theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic_and_leading_cover_real :
    CalculusRule.CoveredByVariants written [] [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic, leading] .real :=
  leadingCovers _ rfl rfl rfl

end OSR.Rubi
