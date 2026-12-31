module

public import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRefutationsAtProportionalLinearFactors
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Necessity of the determinant guard in the written formula

The determinant occurs inside an actual reciprocal. Its vanishing is not
removed by a zero numerator or by any choice of the residual primitives.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_02Rule015OneOverTwoLinearsExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_02Rule015OneOverTwoLinearsExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_02Rule016TwoLinearPowersClosedFormAsPrinted, rubi01_01_01_02Rule016TwoLinearPowersClosedForm] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_02Rule020TwoLinearPowersReduction_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_02Rule020TwoLinearPowersReduction.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_02Rule020TwoLinearPowersReduction] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_02Rule023TwoLinearPowersReduction_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_02Rule023TwoLinearPowersReduction.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_02Rule023TwoLinearPowersReduction] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

end OSR.Rubi
