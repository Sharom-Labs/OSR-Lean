module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtRepeatedQuadraticRoots
public import OSR.Toolkit.RepeatedQuadraticRadical
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions -- shake: keep (export discovers the ordinary proofs here)
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! # A rational residual on the repeated-root square-root chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.CenteredPowerPrimitive (v z)

/-- Keep the original square-root value in a locally constant coefficient;
    only a rational function remains under the integral. -/
def rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical : CalculusRule :=
  { rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted with
    id := rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted.id ++ "ByRemovingRepeatedRadical"
    shape := .antiderivRec
    substs := []
    result := RepeatedQuadraticRadical.result
    integrals := [("I1", RepeatedQuadraticRadical.residual true)]
    conditions := RepeatedQuadraticRadical.conditions }

theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical_holds_real : rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical.HoldsForAllExponents .real :=
  RepeatedQuadraticRadical.rational_reduction InterpretationLaws.real true

theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical_holds_complex : rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| RepeatedQuadraticRadical.rational_reduction InterpretationLaws.complex true

local macro "read_root_case" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted [] [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution] .real := by
  let env : String → ℝ := fun s => if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> read_root_case [env] at ⊢
  · have hp : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
    have hl : ContinuousAt (fun t : ℝ => 1 + t) 0 := by fun_prop
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num)),
      hl.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t ht hL
    have hR := Real.sqrt_ne_zero'.2 ht
    have hQ := ht.le
    have hL0 := hL.ne'
    read_root_case [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, env, ht, hQ, hR, hL0] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t ht hdelta
      have hc := ht.1 (.ne (v "c") (z 0)) (by simp [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted])
      refine ⟨?_, ht.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical, RepeatedQuadraticRadical.conditions, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · read_root_case [OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hc
    · intro env t ht hdelta
      refine ⟨?_, ht.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, List.mem_cons, List.not_mem_nil, or_false] at h
      subst cond
      read_root_case [hdelta] at ⊢

theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted [] [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> read_root_case [env] at ⊢
  · have hp : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
    have hl : ContinuousAt (fun t : ℂ => 1 + t) 0 := by fun_prop
    filter_upwards [hp.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
      hl.eventually_ne (show (1 + (0 : ℂ)) ≠ 0 by norm_num)] with t ht hL0
    have hR := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero ht)
    have hQ : 1 + 2*t + t^2 ∈ Complex.slitPlane := ht
    read_root_case [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, env, hQ, hR, hL0] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t ht hdelta
      have hc := ht.1 (.ne (v "c") (z 0)) (by simp [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted])
      refine ⟨?_, ht.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrintedByRemovingRepeatedRadical, RepeatedQuadraticRadical.conditions, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · read_root_case [OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hc
    · intro env t ht hdelta
      refine ⟨?_, ht.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, List.mem_cons, List.not_mem_nil, or_false] at h
      subst cond
      read_root_case [hdelta] at ⊢

end OSR.Rubi
