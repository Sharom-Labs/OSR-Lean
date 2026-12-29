module

public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsAtZeroQuadraticIntercept
public import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules002To003

@[expose] public section

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower Filter Topology

local notation "original" => rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm
local notation "atZero" => rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept
local notation "elsewhere" => rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate

private theorem realSourceAtOne (a b : ℝ) (h : 0 < a + b) :
    (CoverageReading.real HeadInterpretation.none).SourceAt original
      (fun n => if n = "a" then a else b) 1 := by
  have hcont : ContinuousAt (fun x : ℝ => a + b * x ^ 2) 1 :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))
  have hpos : ∀ᶠ x : ℝ in 𝓝 1, 0 < a + b * x ^ 2 :=
    hcont (Ioi_mem_nhds (by simpa using h))
  refine And.intro (by simp [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm]) (hpos.mono fun x hx => ?_)
  simp [CoverageReading.real, rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads,
    FieldInterpretation.real, Function.update_of_ne, hx, ne_of_gt hx, Real.rpow_pos_of_pos hx]

/-- The two primitives cover the written quadratic source, including a zero intercept. -/
theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm_covered_by_variants_real :
    CalculusRule.CoveredByVariants original [] [atZero, elsewhere] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp hv
      exact ⟨rfl, rfl, rfl⟩
  · exact ⟨HeadInterpretation.none, _, 1, by simp [HeadInterpretation.Admits], realSourceAtOne 1 0 (by norm_num)⟩
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "a") ?_ ?_
    · intro env t ht hz
      exact ⟨by simp [CoverageReading.real, rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hz], ht.2⟩
    · intro env t ht hn
      exact ⟨by simp [CoverageReading.real, rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate, rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hn], ht.2⟩

/-- The nonzero-intercept variant alone misses the real source at `a = 0, b = x = 1`. -/
theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm_nondegenerate_does_not_cover_real :
    ¬ CalculusRule.CoveredByVariants original [] [elsewhere] .real := by
  intro h
  obtain ⟨v, hv, ha⟩ := h.2.2.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits])
    _ 1 (realSourceAtOne 0 1 (by norm_num))
  obtain rfl := List.mem_singleton.mp hv
  simpa [CoverageReading.real, rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate, rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, evalWithPowers] using ha.1

/-- The same split covers the complex source on its own principal branches. -/
theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm_covered_by_variants_complex :
    CalculusRule.CoveredByVariants original [] [atZero, elsewhere] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp hv
      exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, fun n => if n = "a" then 1 else 0, 1,
      by simp [HeadInterpretation.Admits], ?_⟩
    refine And.intro (by simp [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm])
      (Eventually.of_forall fun x => ?_)
    simp [CoverageReading.complex, rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm,
      HasValueOffCuts, evalWithPowers, Function.update_of_ne, PowerExtension.complexWithHeads,
      Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.closed, PrincipalDomain.complex, Complex.slitPlane]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "a") ?_ ?_
    · intro env t ht hz
      exact ⟨by simp [CoverageReading.complex,
        rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hz], ht.2⟩
    · intro env t ht hn
      exact ⟨by simp [CoverageReading.complex,
        rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate,
        rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hn], ht.2⟩

local notation "reduction" => rubi01_01_02_01Rule003QuadraticBinomialPowerReduction
local notation "zeroReduction" => rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept
local notation "nonzeroReduction" => rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate

/-- The real reduction, with its written order tests, also has a zero-intercept case. -/
theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReduction_covered_by_variants_real :
    CalculusRule.CoveredByVariants reduction [] [zeroReduction, nonzeroReduction] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp hv
      exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, fun n => if n = "a" then 1 else if n = "p" then -5/2 else 0,
      1, by simp [HeadInterpretation.Admits], ?_⟩
    refine ⟨?_, Eventually.of_forall fun x => ?_⟩
    · norm_num [CoverageReading.real, rubi01_01_02_01Rule003QuadraticBinomialPowerReduction,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, Expr.closed, Expr.varList]
    · simp [CoverageReading.real, rubi01_01_02_01Rule003QuadraticBinomialPowerReduction,
        DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, Function.update_of_ne]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "a") ?_ ?_
    · intro env t ht hz
      refine ⟨?_, ht.2⟩
      exact fun c hm => (List.mem_cons.mp hm).elim (fun he => by
        subst c
        simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hz) (ht.1 c)
    · intro env t ht hn
      have hp := ht.1 _ (by simp [rubi01_01_02_01Rule003QuadraticBinomialPowerReduction] : Condition.gt (.int 0)
        (.app2 .add (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) ∈ rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.conditions)
      refine ⟨?_, ht.2⟩
      have hp' : env "p" + 3 * (2 : ℝ)⁻¹ < 0 := by
        simpa [CoverageReading.real, ConditionHoldsWithPowers, evalWithPowers, PowerExtension.realWithHeads,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one] using hp.2.2
      have hn' : env "p" + 1 ≠ 0 := by intro h; norm_num at hp'; linarith
      simp [CoverageReading.real, rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hn, hn']

/-- The same zero-intercept split covers the complex reduction on the source branches. -/
theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReduction_covered_by_variants_complex :
    CalculusRule.CoveredByVariants reduction [] [zeroReduction, nonzeroReduction] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp hv
      exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, fun n => if n = "a" then 1 else if n = "p" then -5/2 else 0,
      1, by simp [HeadInterpretation.Admits], ?_⟩
    refine ⟨?_, Eventually.of_forall fun x => ?_⟩
    · norm_num [CoverageReading.complex, rubi01_01_02_01Rule003QuadraticBinomialPowerReduction,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, Complex.cpow_neg_one, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, Expr.closed, Expr.varList]
    · simp [CoverageReading.complex, rubi01_01_02_01Rule003QuadraticBinomialPowerReduction,
        HasValueOffCuts, evalWithPowers, PowerExtension.complexWithHeads, Function.update_of_ne,
        Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        Expr.closed, PrincipalDomain.complex, Complex.slitPlane]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "a") ?_ ?_
    · intro env t ht hz
      refine ⟨?_, ht.2⟩
      exact fun c hm => (List.mem_cons.mp hm).elim (fun he => by
        subst c
        simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hz) (ht.1 c)
    · intro env t ht hn
      have hp := ht.1 _ (by simp [rubi01_01_02_01Rule003QuadraticBinomialPowerReduction] : Condition.gt (.int 0)
        (.app2 .add (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) ∈ rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.conditions)
      refine ⟨?_, ht.2⟩
      have hn' : env "p" + 1 ≠ 0 := by
        intro h
        have h' : env "p" = -1 := eq_neg_of_add_eq_zero_left h
        have hp' := hp.2.2
        norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, evalWithPowers,
          PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
          FieldInterpretation.complex, Complex.cpow_neg_one, h'] at hp'
      simp [CoverageReading.complex, rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hn, hn']

end OSR.Rubi
