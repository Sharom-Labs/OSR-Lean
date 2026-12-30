module

public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedSubstitution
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

/-- If the tangent phase is stationary, the divided secant is a constant. -/
def rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionStationary : CalculusRule :=
  { rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution with
    id := "integration.rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionStationary"
    shape := .antideriv
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") (.app2 .mul (.app1 .sec (.var "e"))
      (.pow (Toolkit.rootExpression (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.var "e")))) (.int 2)) (.int (-1))))
    integrals := []
    substs := [] }

theorem rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionStationary_holds_complex :
    rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionStationary.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| by
  let L := InterpretationLaws.complex
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  slope_values [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionStationary] at hc hF ⊢
  simp only [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution] at hF ⊢
  slope_values [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution] at hF ⊢

  simp only [hc, zero_mul, add_zero] at hF ⊢
  let z := FieldInterpretation.complex.fn .sec (env "e") *
    (FieldInterpretation.complex.root (env "a" + env "b" * FieldInterpretation.complex.tan (env "e")) 2)⁻¹
  exact ⟨fun v => v * z, z, by simpa only [one_mul] using (hasDerivAt_id' t).mul_const z,
    rfl, hF.mono fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution_covered_by_variants_complex :
    rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution.CoveredByVariants [] [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionStationary, rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℂ)
    have K := PowerDerivativeLaws.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else 0
    have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    constructor
    · norm_num [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, K.pow_two, Complex.I_sq, env, Toolkit.sumExpression,
        Toolkit.powerExpression, Toolkit.variableExpression, Toolkit.integerExpression]
    · refine .of_forall fun t => ?_
      norm_num [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        Toolkit.sumExpression, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.rootExpression,
        Toolkit.variableExpression, Toolkit.integerExpression, env, Complex.mem_slitPlane_iff, i2, complex_sqrt_one]
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t ⟨_, ht⟩ hf
      refine ⟨?_, ht⟩
      simp [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionStationary, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, hf]
    · intro env t ⟨hc, ht⟩ hf
      refine ⟨?_, ht⟩
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        ConditionHoldsWithPrincipalValues, K.pow_two,
        Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.variableExpression, Toolkit.integerExpression] at hc
      have hv := ht.self_of_nhds
      simp [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        Toolkit.sumExpression, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.rootExpression,
        Toolkit.variableExpression, Toolkit.integerExpression] at hv
      have ha : env "a" ≠ 0 := by
        intro h
        have hb : env "b" = 0 := by simpa [h] using hc

        have hne := K.ne_zero_of_ne_zero_or_powDefined_neg_one hv.2.2
        exact hne (by simp [h, hb, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, complex_sqrt_eq_zero])

      have hb : env "b" ≠ 0 := fun h => ha (by simpa [h] using hc)
      simp [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, K.pow_two, hc, ha, hb, hf]

end OSR.Rubi
