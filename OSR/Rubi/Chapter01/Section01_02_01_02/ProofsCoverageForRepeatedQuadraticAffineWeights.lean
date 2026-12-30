module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtRepeatedQuadraticRoots
public import OSR.Toolkit.RepeatedQuadraticAffineWeights
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReductionsReleaseRules061To068WithPowersOfLinearAndQuadratic -- shake: keep (export discovers the ordinary proofs here)

@[expose] public section

/-! # Coverage by raising the order of a repeated quadratic with an affine weight -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.CenteredPowerPrimitive (v z)
open OSR.Toolkit.RepeatedQuadraticOrderShift (shiftedResult shiftedResidual)
open OSR.Toolkit.RepeatedQuadraticAffineWeights

local macro "read_case" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, Function.update] $loc)

/-- Raise the quadratic order at its repeated root, retaining the affine weight. -/
def rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot : CalculusRule :=
  { rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted.id ++ "ByRaisingOrderAtRepeatedRoot"
    result := shiftedResult (weight .affine)
    integrals := [("I1", shiftedResidual (weightSlope .affine))]
    conditions := [repeated, genuine, rateNonzero] }

theorem rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot_holds_real : rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot.HoldsForAllExponents .real :=
  affine_weighted_reduction InterpretationLaws.real .affine

theorem rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot_holds_complex : rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| affine_weighted_reduction InterpretationLaws.complex .affine

theorem rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> read_case [env, intValue?_eq_some_iff] at ⊢
  · have hp : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t hq
    have hq0 := hq.ne'
    read_case [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, env, hq, hq0] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : 2 * env "p" + 1 ≠ 0 := by
        linarith [hp]
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
      · read_case [rateNonzero, OSR.Toolkit.RepeatedQuadraticOrderShift.rate, hj] at ⊢
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : env "p" + 1 ≠ 0 := by
        linarith [hp]
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      
      · read_case [hD] at ⊢
      · read_case [hj] at ⊢

theorem rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> read_case [env, intValue?_eq_some_iff] at ⊢
    intro h
    rw [Complex.cpow_neg_one] at h
    field_simp at h
    norm_num at h
  · have hp : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
    filter_upwards [hp.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with t hq
    have hq0 := Complex.slitPlane_ne_zero hq
    have hQ : 1 + 2*t + t^2 ∈ Complex.slitPlane := hq
    read_case [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, env, hQ, hq0] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : 2 * env "p" + 1 ≠ 0 := by
        intro h; have he := congrArg Complex.re h; norm_num at he; linarith [hp.2]
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
      · read_case [rateNonzero, OSR.Toolkit.RepeatedQuadraticOrderShift.rate, hj] at ⊢
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : env "p" + 1 ≠ 0 := by
        intro h; have he := congrArg Complex.re h; norm_num at he; linarith [hp.2]
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      
      · read_case [hD] at ⊢
      · read_case [hj] at ⊢

end OSR.Rubi
