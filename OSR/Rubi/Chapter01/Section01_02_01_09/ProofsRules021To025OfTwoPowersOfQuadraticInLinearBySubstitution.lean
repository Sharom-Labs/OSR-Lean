module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedRules021To026
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi
