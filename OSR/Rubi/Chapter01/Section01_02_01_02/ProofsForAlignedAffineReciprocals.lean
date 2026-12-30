module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsOfWrittenAlignedAffineDiscriminants
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.WithExt
public import OSR.Toolkit.CenteredAffineQuadraticWithResultant
import OSR.Toolkit.ConstantAffinePower
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Affine alignment with a separating resultant

These charts replace the literal discriminant denominators without
requiring nonzero intercepts or a genuine degree-two quadratic.
A stationary affine factor is pulled out of the residual instead.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.AffineQuadraticReciprocals (v mul add)
open OSR.Toolkit.CenteredAffineQuadraticWithResultant

/-- The normalized formula does not divide by either intercept. -/
def rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant : CalculusRule :=
  { rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted with
    id := rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.id ++ "WithSeparatingResultant"
    result := inverseResult
    integrals := inverseIntegrals
    conditions := inverseTests }

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant_holds_real :
    rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (aligned_inverse InterpretationLaws.real)

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant_holds_complex :
    rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (aligned_inverse InterpretationLaws.complex)

/-- The constant affine denominator supplies a constant reciprocal. -/
def rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor : CalculusRule :=
  { rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted with
    id := rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.id ++ "AtStationaryAffineFactor"
    result := mul (.pow (v "d") (z (-1))) (v "I1")
    integrals := [("I1", mul (z 1) (.pow quad (z (-1))))]
    conditions := [.eq (v "e") (z 0)] }

private theorem pull_affine_reciprocal {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  exact StationaryDenominator.pull_product_inverse L StationaryDenominator.first_affine (by decide)

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor_holds_real :
    rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (pull_affine_reciprocal InterpretationLaws.real)

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor_holds_complex :
    rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (pull_affine_reciprocal InterpretationLaws.complex)

/-- A repeated quadratic at the affine root gives a rational primitive. -/
def rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot : CalculusRule :=
  { rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted with
    id := rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.id ++ "AtAlignedRepeatedRoot"
    shape := .antideriv
    result := repeatedInversePrimitive
    integrals := []
    conditions := repeatedInverseTests }

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot_holds_real :
    rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (repeated_inverse_holds InterpretationLaws.real)

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot_holds_complex :
    rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (repeated_inverse_holds InterpretationLaws.complex)

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem scale_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem scale_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

-- Both readings use the written affine factor and the whole quadratic.
-- The real and complex witnesses differ only in positivity versus slit-plane membership.
local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    PowerExtension.complexWithHeads, PowerExtension.complex, Expr.closed, Expr.variesWith,
    Expr.varList, CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables,
    PrincipalDomain.complex, intValue?_eq_some_iff, Function.update,
    v, z, a, b, c, d, e, add, mul, aligned, inverseTests, repeatedInverseTests, sep,
    AlignedAffineQuadraticSelectors.alignedTest, Real.rpow_natCast, Complex.cpow_natCast] $loc)

/-- The three charts cover the whole real local source domain. -/
theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted [] [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot] .real := by
  let env : String → ℝ := fun s => if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, env] at ⊢
  · filter_upwards [sample_real, scale_real] with v hv hl
    have hD := mul_ne_zero hl.ne' hv.ne'
    read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, env, hD] at ⊢
  · intro E _ env t ht
    have K := PowerDerivativeLaws.realWithHeads E
    have hAlign := ht.1 aligned (by simp [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, aligned])
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor, he] at ⊢
    · by_cases hD : env "a" * env "e" ^ 2 + -(env "c" * env "d" ^ 2) = 0
      · refine ⟨rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot, repeatedInverseTests, sep, aligned, K.pow_two, he, hD] at ⊢
        read_chart [aligned] at hAlign
        exact hAlign
      · refine ⟨rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant, inverseTests, sep, aligned, K.pow_two, hD] at ⊢
        read_chart [aligned] at hAlign
        exact hAlign

/-- The three charts cover the whole complex local source domain. -/
theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted [] [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, env] at ⊢
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    have hD := mul_ne_zero hln hn
    read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, env, hD] at ⊢
  · intro E _ env t ht
    have K := PowerDerivativeLaws.complexWithHeads E
    have hAlign := ht.1 aligned (by simp [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAsPrinted, aligned])
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtStationaryAffineFactor, he] at ⊢
    · by_cases hD : env "a" * env "e" ^ 2 + -(env "c" * env "d" ^ 2) = 0
      · refine ⟨rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionAtAlignedRepeatedRoot, repeatedInverseTests, sep, aligned, K.pow_two, he, hD] at ⊢
        read_chart [aligned] at hAlign
        exact hAlign
      · refine ⟨rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansionWithSeparatingResultant, inverseTests, sep, aligned, K.pow_two, hD] at ⊢
        read_chart [aligned] at hAlign
        exact hAlign

end OSR.Rubi
