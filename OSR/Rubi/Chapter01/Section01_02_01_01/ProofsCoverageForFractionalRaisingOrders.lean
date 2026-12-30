module

public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsQuadraticOnlyRecurrences
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRules001To025AndVersion4_16Rules003To005OfQuadraticPower -- shake: keep (export discovers the refutations here)
import OSR.Toolkit.ConditionWeakening

@[expose] public section

/-! # The fractional-order quadratic recurrence without a discriminant divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the complementary recurrence, which lowers the order instead of raising it.
Its divisor is already nonzero under the written selectors `c ≠ 0` and `p < -1`. -/
def rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder : CalculusRule :=
  { rubi01_02_01_01Rule017QuadraticPowerReduction with
    id := rubi01_02_01_01Rule017QuadraticPowerReduction.id ++ "ByLoweringOrder"
    result := rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.result
    integrals := rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.integrals
    conditions := rubi01_02_01_01Rule017QuadraticPowerReduction.conditions }

theorem rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder_holds_real :
    rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder.HoldsForAllExponents .real :=
  ReductionHoldsForAllExponents.of_implied_conditions (strong := rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder.conditions)
    (by
      intro env hc
      have hp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder, rubi01_02_01_01Rule017QuadraticPowerReduction])
      have hc0 := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder, rubi01_02_01_01Rule017QuadraticPowerReduction])
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real] at hp hc0
      intro c h
      simp [rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor] at h
      rcases h with rfl | rfl
      · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc0
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
        linarith
    ) (rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.real)

theorem rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder_holds_complex :
    rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  ReductionHoldsForAllExponents.of_implied_conditions (strong := rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder.conditions)
    (by
      intro env hc
      have hp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder, rubi01_02_01_01Rule017QuadraticPowerReduction])
      have hc0 := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder, rubi01_02_01_01Rule017QuadraticPowerReduction])
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex] at hp hc0
      intro c h
      simp [rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor] at h
      rcases h with rfl | rfl
      · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc0
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
        intro hz
        have h := congrArg Complex.re hz
        simp at h
        linarith only [hp.2, h]
    ) (rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.complex)

local macro "read_case" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

theorem rubi01_02_01_01Rule017QuadraticPowerReduction_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_01Rule017QuadraticPowerReduction [] [rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder] .real := by
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_01Rule017QuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> read_case [env] at ⊢
  · have hp : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t ht
    read_case [rubi01_02_01_01Rule017QuadraticPowerReduction, env, ht] at ⊢
  · intro E _ rho t ht
    exact ⟨rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder, List.mem_cons_self, ht.1, ht.2⟩

theorem rubi01_02_01_01Rule017QuadraticPowerReduction_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_01Rule017QuadraticPowerReduction [] [rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_01Rule017QuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> read_case [env] at ⊢
  · have hp : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
    filter_upwards [hp.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with t ht
    read_case [rubi01_02_01_01Rule017QuadraticPowerReduction, env, ht] at ⊢
    exact Or.inl (Complex.mem_slitPlane_iff.2 ht)
  · intro E _ rho t ht
    exact ⟨rubi01_02_01_01Rule017QuadraticPowerReductionByLoweringOrder, List.mem_cons_self, ht.1, ht.2⟩

end OSR.Rubi
