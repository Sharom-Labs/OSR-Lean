module

public import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsOfPositiveRadicalScales
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.RealPowerValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! The positive magnitude normalization accepts the written source conditions and adds no cuts. -/

/-- The positive scale preserves every real source neighborhood of the written rule. -/
theorem rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted []
      [rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewriting, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingPositiveRadicalScale] .real := by
  let a : ℝ := 2
  let b : ℝ := -1
  let env : String → ℝ := fun s => if s = "a" then a else if s = "b" then b else 1
  refine ⟨by simp, ?_, ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · norm_num [env, a, b, CoverageReading.real, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads,
      PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one]
  · have hx : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := isOpen_Ioi.mem_nhds (by norm_num)
    have hq : ∀ᶠ v : ℝ in 𝓝 1, 0 < a + b * v ^ 2 :=
      (show Continuous (fun v : ℝ => a + b * v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [a, b]))
    filter_upwards [hx, hq] with v hv hrad
    norm_num [rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewriting, CoverageReading.real, env, Function.update,
      DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
      Real.rpow_natCast, Real.rpow_neg_one, real_root_two_eq, Real.sqrt_ne_zero', hv, hv.ne', hrad, hrad.ne']
    have hp : 0 < 2 + -v ^ 2 := by simpa [a, b] using hrad
    exact ⟨Or.inr (Or.inl (by linarith)), Or.inl ⟨(Real.rpow_pos_of_pos hv _).ne',
      (Real.rpow_pos_of_pos hp _).ne'⟩⟩
  · intro E _ env t h
    exact ⟨rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingPositiveRadicalScale, by simp, h.1, h.2⟩

/-- The positive scale preserves every real source neighborhood of the written rule. -/
theorem rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted []
      [rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewriting, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingPositiveRadicalScale] .real := by
  let a : ℝ := 2
  let b : ℝ := -1
  let env : String → ℝ := fun s => if s = "a" then a else if s = "b" then b else 1
  refine ⟨by simp, ?_, ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · norm_num [env, a, b, CoverageReading.real, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads,
      PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one]
  · have hx : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := isOpen_Ioi.mem_nhds (by norm_num)
    have hq : ∀ᶠ v : ℝ in 𝓝 1, 0 < a + b * v ^ 2 :=
      (show Continuous (fun v : ℝ => a + b * v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [a, b]))
    filter_upwards [hx, hq] with v hv hrad
    norm_num [rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewriting, CoverageReading.real, env, Function.update,
      DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
      Real.rpow_natCast, Real.rpow_neg_one, real_root_two_eq, Real.sqrt_ne_zero', hv, hv.ne', hrad, hrad.ne']
    have hp : v ^ 2 < 2 := by simpa [a, b] using hrad
    exact ⟨hv.le, hp.le, Or.inl hp⟩
  · intro E _ env t h
    exact ⟨rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingPositiveRadicalScale, by simp, h.1, h.2⟩

end OSR.Rubi
