module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsConstantTermsOfTrinomialQuotients
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsOfExpansionsAtZeroDenominatorIntercept
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The literal written selectors, including the discriminant and original order tests. -/
def rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten : CalculusRule :=
  { rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "p") (.int 0), .gt (.int 0) (.var "m")] }

/-- When the denominator is constant, take its reciprocal outside the integral. -/
def rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtConstantDenominator : CalculusRule :=
  { rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion with
    id := "integration.rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtConstantDenominator"
    result := .app2 .mul (.pow (.var "d") (.int (-1))) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
      (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))],
    conditions := [.eq (.var "e") (.int 0), .ne (.var "d") (.int 0)] }

local notation "written" => rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten
local notation "constantCase" => rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtConstantDenominator
local notation "zeroCase" => rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept
local notation "movingCase" => rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder


private theorem constant_denominator {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (constantCase).conditions
      (constantCase).body (constantCase).result (constantCase).integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtConstantDenominator,
    rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, L.pow.pow_neg_one] at hcs hF ⊢
  obtain ⟨he, hd⟩ := hcs
  exact ⟨hF.1, fun Φ hΦ => ⟨Or.inl hd, by
    simpa [he, mul_comm] using hΦ.const_mul ((env "d")⁻¹)⟩⟩

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtConstantDenominator_holds_real : (constantCase).HoldsForAllExponents .real :=
  constant_denominator _ _ InterpretationLaws.real

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtConstantDenominator_holds_complex : (constantCase).HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| constant_denominator _ _ InterpretationLaws.complex

private theorem sameSource : ∀ v ∈ [constantCase, zeroCase, movingCase],
    v.x = (written).x ∧ v.body = (written).body ∧ v.independent = (written).independent := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- A constant denominator, a monomial denominator, and the ordinary expansion cover the written source. -/
theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants written [] [constantCase, zeroCase, movingCase] .real := by
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "n2" then 2 else 1
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.real, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.real, PowerExtension.realWithHeads, env]
    · apply eventually_near_one_of_half_lt_lt_two
      intro v hv _
      have hx : 0 < v := lt_trans (by norm_num) hv
      have hx2 : 0 < v ^ 2 := pow_pos hx _
      have hq : 0 < 1 + v + v ^ 2 := by positivity
      real_defined [CoverageReading.real, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, PowerExtension.real, PowerExtension.realWithHeads,
        Function.update, intValue?_eq_some_iff, env, hx, hx.ne', hx2, hx2.ne', hq, hq.ne']
  · intro E _ env t ht
    have cs := ht.1
    simp [CoverageReading.real, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers] at cs
    have hv := ht.2.self_of_nhds
    have denom (he : env "e" = 0) : env "d" ≠ 0 := by
      intro hd
      simp [CoverageReading.real, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.real, PowerExtension.realWithHeads, Function.update, intValue?_eq_some_iff, he, hd,
        Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hv
      exact hv.2.2.elim fun k hk => by
        have hk' : k = -1 := by exact_mod_cast hk.1.symm
        omega
    by_cases he : env "e" = 0
    · refine ⟨constantCase, by simp, ?_, ht.2⟩
      simpa [
        CoverageReading.real, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtConstantDenominator,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        he] using denom he
    by_cases hd : env "d" = 0
    · have hf : env "f" ≠ 0 := by
        intro h
        simp [CoverageReading.real, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
          rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
          rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
          evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          PowerExtension.real, PowerExtension.realWithHeads, Function.update, intValue?_eq_some_iff, h,
          Expr.variesWith, Expr.varList,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hv
      refine ⟨zeroCase, by simp, ?_, ht.2⟩
      simpa [
        CoverageReading.real,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hd,
        he, hf] using cs.2.2.1
    · refine ⟨movingCase, by simp, ?_, ht.2⟩
      simpa [
        CoverageReading.real, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPowers,
        DefinedWithPowers,
        evalWithPowers, he, hd] using And.intro cs.1 cs.2.2.1

/-- A constant denominator, a monomial denominator, and the ordinary expansion cover the written source. -/
theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants written [] [constantCase, zeroCase, movingCase] .complex := by
  let env : String → ℂ := fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "n2" then 2 else 1
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.complex, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complex, PowerExtension.complexWithHeads, env]
    · have hx : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
      have hs (F : ℂ → ℂ) (hc : ContinuousAt F 1) (h1 : F 1 ∈ Complex.slitPlane) :
          ∀ᶠ v : ℂ in 𝓝 1, F v ∈ Complex.slitPlane := hc.eventually (Complex.isOpen_slitPlane.mem_nhds h1)
      have hx2 := hs (fun v => v ^ 2) (by fun_prop) (by simp)
      have hq := hs (fun v => 1 + v + v ^ 2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
      filter_upwards [hx, hx2, hq] with v hx hx2 hq
      norm_num [CoverageReading.complex, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, HasValueOffCuts, Expr.variesWith,
        Expr.varList, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complex, PowerExtension.complexWithHeads,
          Function.update, evalWithPowers, intValue?_eq_some_iff,
        Complex.cpow_natCast, env, hx, hx2, hq, Complex.slitPlane_ne_zero hx]
  · intro E _ env t ht
    have cs := ht.1
    simp [CoverageReading.complex, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, evalWithPowers] at cs
    have hv := ht.2.self_of_nhds
    have denom (he : env "e" = 0) : env "d" ≠ 0 := by
      intro hd
      simp [CoverageReading.complex, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complex, PowerExtension.complexWithHeads,
        Function.update, intValue?_eq_some_iff, he, hd,
        Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hv
      exact hv.2.2.elim fun k hk => by
        have hk' : k = -1 := by exact_mod_cast hk.1.symm
        omega
    by_cases he : env "e" = 0
    · refine ⟨constantCase, by simp, ?_, ht.2⟩
      simpa [CoverageReading.complex,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtConstantDenominator,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        evalWithPowers, he] using denom he
    by_cases hd : env "d" = 0
    · have hf : env "f" ≠ 0 := by
        intro h
        simp [CoverageReading.complex, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsWritten,
          rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted,
          rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complex, PowerExtension.complexWithHeads,
          Function.update, intValue?_eq_some_iff, h, Expr.variesWith, Expr.varList,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hv
      refine ⟨zeroCase, by simp, ?_, ht.2⟩
      simpa [CoverageReading.complex,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        evalWithPowers, hd, he, hf] using cs.2.2.1
    · refine ⟨movingCase, by simp, ?_, ht.2⟩
      simpa [CoverageReading.complex,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder,
        rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, he, hd] using And.intro cs.1 cs.2.2.1

end OSR.Rubi
