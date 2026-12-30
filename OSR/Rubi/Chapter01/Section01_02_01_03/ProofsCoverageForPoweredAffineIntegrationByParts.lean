module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsOfTrinomialReductionsAtProportionalLinears
public import OSR.Toolkit.PoweredAffineIntegrationByParts
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! # Raise the first affine power without separating its roots

The replacement is valid even when the two affine factors are proportional.
The recurrence differentiates both remaining powers rather than dividing by
the determinant of the two affine factors.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open PoweredAffineIntegrationByParts

/-- A replacement result with the original three source factors. -/
def rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower : CalculusRule :=
  { rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:89"
    conditions := regularTests
    result := regularResult
    integrals := regularIntegrals }

theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower_holds_real :
    rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower.HoldsForAllExponents .real :=
  moving InterpretationLaws.real

theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower_holds_complex :
    rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving InterpretationLaws.complex)

/-- A replacement result with the original three source factors. -/
def rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAtStationaryFirstPower : CalculusRule :=
  { rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAtStationaryFirstPower"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:89"
    conditions := stationaryTests
    result := stationaryResult
    integrals := stationaryIntegrals }

theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAtStationaryFirstPower_holds_real :
    rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAtStationaryFirstPower.HoldsForAllExponents .real :=
  stationary InterpretationLaws.real

theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAtStationaryFirstPower_holds_complex :
    rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAtStationaryFirstPower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!] $[$l]?)

private theorem principal_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : ComplexFunctions.sqrt z ≠ 0 := by
  simp [ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, hz]

private theorem base_0_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v :=
  (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_3_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_3_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v + v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private def witness {K : Type} [RCLike K] (s : String) : K :=
  if s = "m" then -2 else if s = "n" then 1/2 else 1

/-- The moving replacement covers the literal statement's full local source domain. -/
theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.CoveredByVariants rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads
      [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads  (by
      simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads,
        rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads, AllHeadsHaveMeaning, Heads.polynomialQuotient, Heads.polynomialRemainder])
    refine ⟨E, (witness : String → ℝ), 0, hE, ?_, ?_⟩
    · real_defined [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, witness, CoverageReading.real, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]
      intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
      omega
    · filter_upwards [base_0_real, base_3_real] with v hL hQ
      real_defined [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, witness, CoverageReading.real, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro E _ env t ht
    refine ⟨rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower, by simp, ?_, ht.2⟩
    have he := ht.1 (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted])
    have hm := ht.1 (.gt (.int (-2)) (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted])
    real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] at he hm
    real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower, regularTests, divisor, AffineQuadraticReciprocals.mul,
      AffineQuadraticReciprocals.add, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, m, he]
    intro hz
    linarith

/-- The moving replacement covers the literal statement's full local source domain. -/
theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.CoveredByVariants rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads
      [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads  (by
      simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads,
        rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads, AllHeadsHaveMeaning, Heads.polynomialQuotient, Heads.polynomialRemainder])
    refine ⟨E, (witness : String → ℂ), 0, hE, ?_, ?_⟩
    · complex_defined [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, witness, CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
      intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
      omega
    · filter_upwards [base_0_complex, base_3_complex] with v hL hQ
      complex_defined [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, witness, CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro E _ env t ht
    refine ⟨rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower, by simp, ?_, ht.2⟩
    have he := ht.1 (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted])
    have hm := ht.1 (.gt (.int (-2)) (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted])
    complex_defined [CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] at he hm
    complex_defined [CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionByIntegratingFirstPower, regularTests, divisor, AffineQuadraticReciprocals.mul,
      AffineQuadraticReciprocals.add, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, m, he]
    intro hz
    have hh := congrArg Complex.re hz
    simp at hh
    linarith

end OSR.Rubi
