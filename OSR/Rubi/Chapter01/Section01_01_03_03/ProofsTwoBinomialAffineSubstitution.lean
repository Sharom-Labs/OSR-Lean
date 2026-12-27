module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Affine substitution in two binomial powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The written result divides by `u1`; no other parameter condition is used. -/
def rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:53"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitutionNonzeroSlope_holds_real : rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitutionNonzeroSlope_holds_complex : rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

end OSR.Rubi
