module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Affine substitutions with only the nonzero Jacobian. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

def rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitution with
  id := "integration.rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:5"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_real : rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_complex : rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

def rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitution with
  id := "integration.rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:6"
  conditions := [.ne (.var "u1") (.int 0)] }

theorem rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_real : rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_complex : rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

end OSR.Rubi
