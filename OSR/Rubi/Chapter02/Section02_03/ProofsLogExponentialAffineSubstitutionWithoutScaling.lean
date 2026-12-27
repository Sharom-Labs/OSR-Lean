module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.AffineSubstitution

@[expose] public section

/-! # Substitute an affine logarithm argument without factoring a power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

/-- Substitute `y = d + e x` while keeping the original affine power's base. -/
def rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower : CalculusRule := { rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution with
  id := "integration.rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:71"
  conditions := [.ne (.var "e") (.int 0)]
  result := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.app2 .add
    (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "g"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.pow (.var "e") (.int (-1))))
    (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "e") (.int (-1))))) (.var "m"))
    (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int 2)))))))] }

theorem rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) : SubstitutionHoldsForAllExponents I P rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower.x rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower.conditions rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower.body rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower.result
      rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower.integrals rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower.substs :=
  substitutionHoldsForAllExponents_affine K "d" "e"
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (by simp [rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower])))
    fun _ _ hb _ => .app2 .mul
      (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (.app1 _ (.app2 _
    (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))) (.int _) (by decide))))) (by decide))

theorem rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_real : CalculusRule.HoldsForAllExponents rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower .real :=
  rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_of_laws PowerDerivativeLaws.real

theorem rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_complex : CalculusRule.HoldsForAllExponents rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["f"] (by decide) <|
  rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_of_laws PowerDerivativeLaws.complex

/-- Substitute `y = d + e x` while keeping the original affine power's base. -/
def rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower : CalculusRule := { rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution with
  id := "integration.rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:77"
  conditions := [.ne (.var "e") (.int 0)]
  result := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.app2 .add
    (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "g"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.pow (.var "e") (.int (-1))))
    (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "e") (.int (-1))))) (.var "m"))
    (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))))] }

theorem rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) : SubstitutionHoldsForAllExponents I P rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower.x rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower.conditions rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower.body rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower.result
      rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower.integrals rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower.substs :=
  substitutionHoldsForAllExponents_affine K "d" "e"
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (by simp [rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower])))
    fun _ _ hb _ => .app2 .mul
      (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.var rfl) (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _
    (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))))) (.int _) (by decide))) (by decide))

theorem rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_real : CalculusRule.HoldsForAllExponents rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower .real :=
  rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_of_laws PowerDerivativeLaws.real

theorem rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_complex : CalculusRule.HoldsForAllExponents rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["f"] (by decide) <|
  rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitutionWithUnscaledPower_holds_of_laws PowerDerivativeLaws.complex

end OSR.Rubi
