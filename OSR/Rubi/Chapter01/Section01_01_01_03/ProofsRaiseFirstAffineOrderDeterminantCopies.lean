module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRaiseFirstAffineOrderByDeterminants
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Raise the first affine order for the two remaining source rules -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep only the hypotheses used by the recurrence and its denominators. -/
def rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions : CalculusRule :=
  { rubi01_01_01_03Rule067ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:67"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions_holds_real : rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_real

example :
    let env : String → ℝ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then 1/3 else 0
    AllConditionsHold .real .real env rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧ TermIsDefined .real .real env rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Rule067ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions_holds_complex : rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_off_all_cuts

example :
    let env : String → ℂ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then 1/3 else 0
    AllConditionsHold .complex .complex env rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧ TermIsDefined .complex .complex env rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Rule067ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Rule067ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Keep only the hypotheses used by the recurrence and its denominators. -/
def rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:59"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions_holds_real : rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_real

example :
    let env : String → ℝ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then 1/3 else 0
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧ TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions_holds_complex : rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_off_all_cuts

example :
    let env : String → ℂ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then 1/3 else 0
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧ TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
