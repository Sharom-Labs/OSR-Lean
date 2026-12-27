module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Affine substitution in a quadratic power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The slope is 2, and the base is positive at x = 1. -/
def affineQuadraticPowerSample : String → ℝ
  | "p" => 0
  | "u1" => 2
  | _ => 1

/-- The only parameter requirement for the affine change of variable is a nonzero slope. -/
def rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection : CalculusRule := { rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution with
  id := "integration.rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:14"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection_holds_real :
    rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (by simp [rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection])

theorem rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection_holds_complex :
    rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (by simp [rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection])

theorem rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineQuadraticPowerSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update affineQuadraticPowerSample "x" 1) rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineQuadraticPowerSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, affineQuadraticPowerSample]
  · norm_num [rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionWithoutSelection, rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution, DefinedWithPowers, evalWithPowers,
      affineQuadraticPowerSample, Function.update, PowerExtension.real, Expr.closed]
  · intro h
    have hm := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, affineQuadraticPowerSample] at hm

end OSR.Rubi
