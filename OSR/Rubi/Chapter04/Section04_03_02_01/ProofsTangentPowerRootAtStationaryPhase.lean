module

public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- If the tangent phase is stationary, the product of the tangent power and square root is a constant. -/
def rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionStationary : CalculusRule :=
  { rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction with
    id := "integration.rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionStationary"
    shape := .antideriv
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") (.app2 .mul
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.var "e")))) (.var "m"))
      (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.var "e")))) (.int 2)))
    integrals := []
    substs := [] }

theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionStationary_holds_complex :
    rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionStationary.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| by
  let L := InterpretationLaws.complex
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  slope_values [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionStationary] at hc hF ⊢
  simp only [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction] at hF ⊢
  slope_values [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction] at hF ⊢

  simp only [hc, zero_mul, add_zero] at hF ⊢
  let z := PowerExtension.complex.pow (env "a" + env "b" * FieldInterpretation.complex.tan (env "e")) (env "m") *
    FieldInterpretation.complex.root (env "c" + env "d" * FieldInterpretation.complex.tan (env "e")) 2
  exact ⟨fun v => v * z, z, by simpa only [one_mul] using (hasDerivAt_id' t).mul_const z,
    rfl, hF.mono fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction_covered_by_variants_complex :
    rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.CoveredByVariants [] [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionStationary, rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℂ)
    have K := PowerDerivativeLaws.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" ∨ s = "c" then 1 else if s = "b" then Complex.I else if s = "m" then -1 else 0
    have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    constructor
    · norm_num [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, K.pow_two, Complex.I_sq, env, Toolkit.sumExpression,
        Toolkit.powerExpression, Toolkit.variableExpression, Toolkit.integerExpression, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    · refine .of_forall fun t => ?_
      norm_num [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        Toolkit.sumExpression, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.rootExpression,
        Toolkit.variableExpression, Toolkit.integerExpression, env, Complex.mem_slitPlane_iff, i2, complex_sqrt_one]
      exact K.defined_neg_one one_ne_zero
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t ⟨_, ht⟩ hf
      refine ⟨?_, ht⟩
      simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionStationary, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, hf]
    · intro env t ⟨hc, ht⟩ hf
      refine ⟨?_, ht⟩
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        ConditionHoldsWithPrincipalValues, K.pow_two] at hc
      have hm : env "m" ≠ 0 := by
        intro h
        simpa [h, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using hc.2.2.2.1
      simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, K.pow_two, hc.1, hc.2.1, hc.2.2.1, hm, hf]

end OSR.Rubi
