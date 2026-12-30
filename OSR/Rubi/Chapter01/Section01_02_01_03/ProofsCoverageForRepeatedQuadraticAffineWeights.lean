module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsAtRepeatedQuadraticRoots
public import OSR.Toolkit.RepeatedQuadraticAffineWeights
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsReductionsEquation -- shake: keep (export discovers the ordinary proofs here)
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsReductionsWeakestRules024To052WithPowersOfLinearAndQuadratic -- shake: keep (export discovers the ordinary proofs here)
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsReductionsWeakestRules053To056OfLinearPowerAndLinearAndQuadraticPowerByReduction -- shake: keep (export discovers the ordinary proofs here)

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
def rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot : CalculusRule :=
  { rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted.id ++ "ByRaisingOrderAtRepeatedRoot"
    result := shiftedResult (weight .product)
    integrals := [("I1", shiftedResidual (weightSlope .product))]
    conditions := [repeated, genuine, rateNonzero] }

theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot_holds_real : rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot.HoldsForAllExponents .real :=
  affine_weighted_reduction InterpretationLaws.real .product

theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot_holds_complex : rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| affine_weighted_reduction InterpretationLaws.complex .product

theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> read_case [env, intValue?_eq_some_iff] at ⊢
  · have hp : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t hq
    have hq0 := hq.ne'
    read_case [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, env, hq, hq0] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : 2 * env "p" + 1 ≠ 0 := by
        linarith [hp]
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
      · read_case [rateNonzero, OSR.Toolkit.RepeatedQuadraticOrderShift.rate, hj] at ⊢
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : env "p" + 1 ≠ 0 := by
        linarith [hp]
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hC
      · read_case [hD] at ⊢
      · read_case [hj] at ⊢

theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> read_case [env, intValue?_eq_some_iff] at ⊢
  · have hp : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
    filter_upwards [hp.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with t hq
    have hq0 := Complex.slitPlane_ne_zero hq
    have hQ : 1 + 2*t + t^2 ∈ Complex.slitPlane := hq
    read_case [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, env, hQ, hq0] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : 2 * env "p" + 1 ≠ 0 := by
        intro h; have he := congrArg Complex.re h; norm_num at he; linarith [hp.2]
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
      · read_case [rateNonzero, OSR.Toolkit.RepeatedQuadraticOrderShift.rate, hj] at ⊢
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : env "p" + 1 ≠ 0 := by
        intro h; have he := congrArg Complex.re h; norm_num at he; linarith [hp.2]
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hC
      · read_case [hD] at ⊢
      · read_case [hj] at ⊢

/-- Raise the quadratic order at its repeated root, retaining the affine weight. -/
def rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot : CalculusRule :=
  { rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.id ++ "ByRaisingOrderAtRepeatedRoot"
    result := shiftedResult (weight .poweredProduct)
    integrals := [("I1", shiftedResidual (weightSlope .poweredProduct))]
    conditions := [repeated, genuine, rateNonzero] }

theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot_holds_real : rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot.HoldsForAllExponents .real :=
  affine_weighted_reduction InterpretationLaws.real .poweredProduct

theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot_holds_complex : rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| affine_weighted_reduction InterpretationLaws.complex .poweredProduct

theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_case [env, intValue?_eq_some_iff] at ⊢
  · have hp : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
    have ha : ContinuousAt (fun t : ℝ => 1 + t) 0 := by fun_prop
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num)),
      ha.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t hq hA
    have hq0 := hq.ne'
    read_case [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hq, hq0, hA] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : 2 * env "p" + 1 ≠ 0 := by
        linarith [hp]
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
      · read_case [rateNonzero, OSR.Toolkit.RepeatedQuadraticOrderShift.rate, hj] at ⊢
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : env "p" + 1 ≠ 0 := by
        linarith [hp]
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hs.1 _ (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      · read_case [hD] at ⊢
      · read_case [hj] at ⊢

theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_case [env, intValue?_eq_some_iff] at ⊢
  · have hp : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
    have ha : ContinuousAt (fun t : ℂ => 1 + t) 0 := by fun_prop
    filter_upwards [hp.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
      ha.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with t hq hA
    have hq0 := Complex.slitPlane_ne_zero hq
    have hQ : 1 + 2*t + t^2 ∈ Complex.slitPlane := hq
    have hL : 1 + t ∈ Complex.slitPlane := hA
    read_case [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hQ, hq0, hL] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : 2 * env "p" + 1 ≠ 0 := by
        intro h; have he := congrArg Complex.re h; norm_num at he; linarith [hp.2]
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
      · read_case [rateNonzero, OSR.Toolkit.RepeatedQuadraticOrderShift.rate, hj] at ⊢
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : env "p" + 1 ≠ 0 := by
        intro h; have he := congrArg Complex.re h; norm_num at he; linarith [hp.2]
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hs.1 _ (by simp [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      · read_case [hD] at ⊢
      · read_case [hj] at ⊢

/-- Raise the quadratic order at its repeated root, retaining the affine weight. -/
def rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot : CalculusRule :=
  { rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.id ++ "ByRaisingOrderAtRepeatedRoot"
    result := shiftedResult (weight .poweredProduct)
    integrals := [("I1", shiftedResidual (weightSlope .poweredProduct))]
    conditions := [repeated, genuine, rateNonzero] }

theorem rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot_holds_real : rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot.HoldsForAllExponents .real :=
  affine_weighted_reduction InterpretationLaws.real .poweredProduct

theorem rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot_holds_complex : rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| affine_weighted_reduction InterpretationLaws.complex .poweredProduct

theorem rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 3 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_case [env, intValue?_eq_some_iff] at ⊢
  · have hp : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
    have ha : ContinuousAt (fun t : ℝ => 1 + t) 0 := by fun_prop
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num)),
      ha.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t hq hA
    have hq0 := hq.ne'
    read_case [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hq, hq0, hA] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : 2 * env "p" + 1 ≠ 0 := by
        linarith [hp]
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
      · read_case [rateNonzero, OSR.Toolkit.RepeatedQuadraticOrderShift.rate, hj] at ⊢
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : env "p" + 1 ≠ 0 := by
        linarith [hp]
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hC
      · read_case [hD] at ⊢
      · read_case [hj] at ⊢

theorem rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 3 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_case [env, intValue?_eq_some_iff] at ⊢
  · have hp : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
    have ha : ContinuousAt (fun t : ℂ => 1 + t) 0 := by fun_prop
    filter_upwards [hp.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
      ha.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with t hq hA
    have hq0 := Complex.slitPlane_ne_zero hq
    have hQ : 1 + 2*t + t^2 ∈ Complex.slitPlane := hq
    have hL : 1 + t ∈ Complex.slitPlane := hA
    read_case [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hQ, hq0, hL] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : 2 * env "p" + 1 ≠ 0 := by
        intro h; have he := congrArg Complex.re h; norm_num at he; linarith [hp.2]
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrintedByRaisingOrderAtRepeatedRoot, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
      · read_case [rateNonzero, OSR.Toolkit.RepeatedQuadraticOrderShift.rate, hj] at ⊢
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, genuine])
      have hp := hs.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted])
      read_case [Int.cast_neg] at hp
      have hj : env "p" + 1 ≠ 0 := by
        intro h; have he := congrArg Complex.re h; norm_num at he; linarith [hp.2]
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_03Rule053LinearPowerTimesLinearTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hC
      · read_case [hD] at ⊢
      · read_case [hj] at ⊢

end OSR.Rubi
