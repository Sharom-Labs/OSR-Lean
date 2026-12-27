module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Affine substitutions with only the nonzero Jacobian. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

def rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitution with
  id := "integration.rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:5"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_real : rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_complex : rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

def rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitution with
  id := "integration.rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:6"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_real : rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_complex : rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

end OSR.Rubi
