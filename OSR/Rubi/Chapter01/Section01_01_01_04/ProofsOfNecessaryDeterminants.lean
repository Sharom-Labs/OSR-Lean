module

public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear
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
theorem rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Version4_16Rule031OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

/-- The written result must fail when the determinant vanishes. -/
theorem rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion_determinant_ne_zero_of_result_defined {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion.result) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion] at h
  read_rule at h
  intro hz
  have h₁ : env "b" * env "c" + -1 * (env "a" * env "d") = 0 := by linear_combination hz
  have h₂ : env "a" * env "d" + -1 * (env "b" * env "c") = 0 := by linear_combination -hz
  simp_all

end OSR.Rubi
