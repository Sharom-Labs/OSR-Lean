module

public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.SubstitutionDomain

/-! # Expand the unpowered factor without dividing by the order

The written recurrence raises a binomial power and divides by `p+1`.
Instead split the unpowered last factor by linearity. The resulting
integrals have one fewer binomial each, and the second carries an
ordinary monomial. This leaves all source powers unchanged and works
also at `p=-1`, including a zero slope or intercept. -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def unpoweredFactorCoordinatePower : Expr := .pow (.var "x") (.var "n")

def unpoweredFactorBinomialPower (a b k : String) : Expr := .pow
  (.app2 .add (.var a) (.app2 .mul (.var b) (.pow (.var "x") (.var k)))) (.var "p")

def splitUnpoweredLastFactor (r : CalculusRule) (F : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "SplitUnpoweredFactor"
    conditions := []
    result := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))
    integrals := [("I1", F), ("I2", .app2 .mul F unpoweredFactorCoordinatePower)] }

private theorem split_last_factor_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (r : CalculusRule) (F : Expr)
    (hF : r.body = .app2 .mul F
      (.app2 .add (.var "c") (.app2 .mul (.var "d") unpoweredFactorCoordinatePower))) :
    let v := splitUnpoweredLastFactor r F
    ReductionHoldsForAllExponents I P "x" v.conditions v.body v.result v.integrals := by
  intro v
  refine L.reductionHolds_of_linear_combination (by rfl) fun env _ x hx => ?_
  simp only [v, splitUnpoweredLastFactor, hF, unpoweredFactorCoordinatePower] at hx ⊢
  read_rule at hx ⊢
  refine ⟨⟨hx.1, hx⟩, ?_⟩
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  ring

/-- Split the unpowered factor into its constant and monomial terms. -/
def rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor : CalculusRule :=
  splitUnpoweredLastFactor rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction (unpoweredFactorBinomialPower "a" "b" "n")

/-- The split preserves each real powered binomial on its source domain. -/
theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor_holds_real :
    rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor.HoldsForAllExponents .real :=
  split_last_factor_holds InterpretationLaws.real rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction _ rfl

/-- The split preserves each principal powered binomial on its source domain. -/
theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor_holds_complex :
    rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide)
    (split_last_factor_holds InterpretationLaws.complex rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction _ rfl)

/-- Split the unpowered factor into its constant and monomial terms. -/
def rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor : CalculusRule :=
  splitUnpoweredLastFactor rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction
    (.app2 .mul (unpoweredFactorBinomialPower "a1" "b1" "non2") (unpoweredFactorBinomialPower "a2" "b2" "non2"))

/-- The split preserves each real powered binomial on its source domain. -/
theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor_holds_real :
    rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor.HoldsForAllExponents .real :=
  split_last_factor_holds InterpretationLaws.real rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction _ rfl

/-- The split preserves each principal powered binomial on its source domain. -/
theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor_holds_complex :
    rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide)
    (split_last_factor_holds InterpretationLaws.complex rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction _ rfl)

open Filter Topology OSR.FractionalPower.RealCounterexample

private def splitSample {𝕜 : Type} [One 𝕜] [OfNat 𝕜 2] [Neg 𝕜] (s : String) : 𝕜 :=
  if s = "p" then -2 else if s = "b2" then -1
  else if s = "a1" || s = "a2" || s = "c" || s = "n" then 2 else 1

private theorem real_samples_regular :
    ∀ᶠ v : ℝ in 𝓝 1, 0 < v ∧ 0 < 2 + -v := by
  refine (lt_mem_nhds (by norm_num)).and ?_
  exact (show ContinuousAt (fun v : ℝ => 2 + -v) 1 by fun_prop).eventually
    (lt_mem_nhds (by norm_num))

private theorem complex_samples_regular :
    ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane ∧ 1 + v ^ 2 ∈ Complex.slitPlane ∧
      2 + v ∈ Complex.slitPlane ∧ 2 + -v ∈ Complex.slitPlane := by
  have h (f : ℂ → ℂ) (hc : ContinuousAt f 1) (hv : f 1 ∈ Complex.slitPlane) :=
    hc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hv)
  exact (h id continuousAt_id (by norm_num [Complex.mem_slitPlane_iff])).and
    ((h (fun v => 1 + v ^ 2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])).and
    ((h (fun v => 2 + v) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])).and
      (h (fun v => 2 + -v) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff]))))

private theorem covers_of_no_conditions {r v : CalculusRule}
    (same : v.x = r.x ∧ v.body = r.body ∧ v.independent = r.independent)
    (hC : v.conditions = []) (hR : v.offCutReal = []) (hK : v.offCutComplex = [])
    (hE : v.excluded = [])
    (hV : ∀ E ρ, (CoverageReading.complex E).defined r ρ r.body →
      (CoverageReading.complex E).defined v ρ v.body) :
    (∀ E : HeadInterpretation ℝ, (CoverageReading.real E).CoversAt r [v]) ∧
    (∀ E : HeadInterpretation ℂ, (CoverageReading.complex E).CoversAt r [v]) := by
  constructor <;> intro E env t h
  · exact ⟨v, by simp, by simp [hC], by simpa [CoverageReading.real, hR, hE, same.1, same.2.1,
      undefinedAtZerosOf, undefinedOnBranchCutsOf] using h.2⟩
  · refine ⟨v, by simp, by simp [hC], ?_⟩
    simpa only [CoverageReading.complex, hK, hE, same.1, undefinedAtZerosOf, undefinedOnBranchCutsOf]
      using h.2.mono (fun x hx => hV E (Function.update env r.x x) hx)

/-- Keep the release selectors, without the added nonzero parameter tests. -/
def rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten : CalculusRule :=
  { rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction with
    id := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction.id ++ "AsWritten"
    conditions := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction.conditions.take 3 }

/-- The division-free split applies at every written real source point. -/
theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten [] [rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, splitSample, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp [rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction] at hc
      rcases hc with rfl | rfl | rfl <;>
        real_defined [CoverageReading.real, splitSample, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads]
    · filter_upwards [real_samples_regular] with v ⟨hv, hb⟩
      have hP : 0 < 1 + v ^ 2 := by positivity
      have hQ : 0 < 2 + v := by positivity
      real_defined [CoverageReading.real, splitSample, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, hv, hb, hP, hQ,
        Real.rpow_two, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · intro E _ env t h
    exact ⟨rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor, by simp, by simp [rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor, splitUnpoweredLastFactor], h.2⟩

/-- The division-free split applies at every written complex source point. -/
theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten [] [rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, splitSample, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp [rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction] at hc
      rcases hc with rfl | rfl | rfl <;>
        norm_num [CoverageReading.complex, splitSample, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
          PowerExtension.complex, PrincipalDomain.complex, Complex.cpow_neg_one,
          Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
    · filter_upwards [complex_samples_regular] with v ⟨hv, ha, hb, hc⟩
      norm_num [CoverageReading.complex, splitSample, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, HasValueOffCuts,
        evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex,
        Function.update, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, Complex.cpow_ofNat, hv, ha, hb, hc]
  · intro E _
    apply (covers_of_no_conditions (r := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten)
      (v := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor)
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_).2 E
    intro D ρ h
    simpa [CoverageReading.complex, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionSplitUnpoweredFactor,
      splitUnpoweredLastFactor, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionAsWritten, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil]
      using h

/-- Keep the release selectors, without the added nonzero parameter tests. -/
def rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten : CalculusRule :=
  { rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction with
    id := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction.id ++ "AsWritten"
    conditions := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction.conditions.take 4 }

/-- The division-free split applies at every written real source point. -/
theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten [] [rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, splitSample, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp [rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        real_defined [CoverageReading.real, splitSample, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads]
    · filter_upwards [real_samples_regular] with v ⟨hv, hb⟩
      have hP : 0 < 1 + v ^ 2 := by positivity
      have hQ : 0 < 2 + v := by positivity
      real_defined [CoverageReading.real, splitSample, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, hv, hb, hP, hQ,
        Real.rpow_two, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · intro E _ env t h
    exact ⟨rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor, by simp, by simp [rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor, splitUnpoweredLastFactor], h.2⟩

/-- The division-free split applies at every written complex source point. -/
theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten [] [rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, splitSample, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp [rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        norm_num [CoverageReading.complex, splitSample, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
          PowerExtension.complex, PrincipalDomain.complex, Complex.cpow_neg_one,
          Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
    · filter_upwards [complex_samples_regular] with v ⟨hv, ha, hb, hc⟩
      norm_num [CoverageReading.complex, splitSample, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, HasValueOffCuts,
        evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex,
        Function.update, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, Complex.cpow_ofNat, hv, ha, hb, hc]
  · intro E _
    apply (covers_of_no_conditions (r := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten)
      (v := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor)
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_).2 E
    intro D ρ h
    simpa [CoverageReading.complex, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionSplitUnpoweredFactor,
      splitUnpoweredLastFactor, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionAsWritten, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil]
      using h

end OSR.Rubi
