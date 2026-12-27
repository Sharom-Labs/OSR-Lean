module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Affine substitution in a linear power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The slope is 2, and the base is positive at x = 1. -/
def affineLinearPowerSample : String → ℝ
  | "m" => 0
  | "u1" => 2
  | _ => 1

/-- The only parameter requirement for the affine change of variable is a nonzero slope. -/
def rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection : CalculusRule := { rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution with
  id := "integration.rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:5"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection_holds_real :
    rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (by simp [rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection])

theorem rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection_holds_complex :
    rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (by simp [rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection])

theorem rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineLinearPowerSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update affineLinearPowerSample "x" 1) rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineLinearPowerSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, affineLinearPowerSample]
  · norm_num [rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionWithoutSelection, rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution, DefinedWithPowers, evalWithPowers,
      affineLinearPowerSample, Function.update, PowerExtension.real, Expr.closed]
  · intro h
    have hm := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, affineLinearPowerSample] at hm

/-- The only parameter requirement for the affine change of variable is a nonzero slope. -/
def rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection : CalculusRule := { rubi01_01_01_01Rule024LinearPowerSubstitution with
  id := "integration.rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:24"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection_holds_real :
    rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (by simp [rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection])

theorem rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection_holds_complex :
    rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (by simp [rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection])

theorem rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineLinearPowerSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update affineLinearPowerSample "x" 1) rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi01_01_01_01Rule024LinearPowerSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineLinearPowerSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, affineLinearPowerSample]
  · norm_num [rubi01_01_01_01Rule024LinearPowerSubstitutionWithoutSelection, rubi01_01_01_01Rule024LinearPowerSubstitution, DefinedWithPowers, evalWithPowers,
      affineLinearPowerSample, Function.update, PowerExtension.real, Expr.closed]
  · intro h
    have hm := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule024LinearPowerSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, affineLinearPowerSample] at hm

end OSR.Rubi
