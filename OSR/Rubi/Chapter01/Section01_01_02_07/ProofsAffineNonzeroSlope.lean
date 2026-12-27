module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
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
def rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution with
  id := "integration.rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:74"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope_holds_real : rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope_holds_complex : rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

end OSR.Rubi
