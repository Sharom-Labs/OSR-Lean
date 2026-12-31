module

public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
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
theorem rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

end OSR.Rubi
