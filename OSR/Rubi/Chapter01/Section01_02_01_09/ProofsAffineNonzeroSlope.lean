module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedRules021To026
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
def rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitution with
  id := "integration.rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2):33"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope_holds_real : rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope_holds_complex : rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- The affine change of variable requires only a nonzero slope. -/
def rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitution with
  id := "integration.rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2):34"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope_holds_real : rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope_holds_complex : rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- The affine change of variable requires only a nonzero slope. -/
def rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitution with
  id := "integration.rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2):35"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope_holds_real : rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope_holds_complex : rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- The affine change of variable requires only a nonzero slope. -/
def rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitution with
  id := "integration.rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2):36"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope_holds_real : rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope_holds_complex : rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- The affine change of variable requires only a nonzero slope. -/
def rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitution with
  id := "integration.rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2):37"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope_holds_real : rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope_holds_complex : rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- The affine change of variable requires only a nonzero slope. -/
def rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope : CalculusRule := { rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitution with
  id := "integration.rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2):38"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope_holds_real : rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

/-- Instance: `u0 = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope_holds_complex : rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

end OSR.Rubi
