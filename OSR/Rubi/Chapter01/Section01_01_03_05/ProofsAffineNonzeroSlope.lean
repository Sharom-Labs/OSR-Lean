module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Affine substitution with a nonzero slope

The literal substitution theorem requires only a nonzero Jacobian. It is
independent of the number of polynomial factors and their exponents.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- The affine change of variable requires only a nonzero slope. -/
def rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:40"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope_holds_real : rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope_holds_complex : rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

end OSR.Rubi
