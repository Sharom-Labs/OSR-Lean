module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Affine substitution in products with two linear factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

def rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitution with
  id := "integration.rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:111"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

end OSR.Rubi
