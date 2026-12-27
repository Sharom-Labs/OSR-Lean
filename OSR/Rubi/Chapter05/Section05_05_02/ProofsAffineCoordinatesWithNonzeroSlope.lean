module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules001To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.LiteralSubstitution

@[expose] public section

/-! # Affine coordinates for inverse secant and cosecant -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

def rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitution with
  id := "integration.rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:3"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope_holds_real :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope_holds_complex :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

def rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitution with
  id := "integration.rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:4"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope_holds_real :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope_holds_complex :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

def rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution with
  id := "integration.rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:11"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope.x rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope.conditions rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope.body rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope.result
      rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope.integrals rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ hb _ => .app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope_holds_real :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope .real :=
  rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope_holds_complex :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

def rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution with
  id := "integration.rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:12"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope.x rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope.conditions rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope.body rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope.result
      rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope.integrals rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ hb _ => .app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope_holds_real :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope .real :=
  rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope_holds_complex :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

end OSR.Rubi
