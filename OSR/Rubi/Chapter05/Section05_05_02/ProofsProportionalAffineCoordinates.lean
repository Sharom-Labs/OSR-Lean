module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules001To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution

@[expose] public section

/-! # Affine substitutions for proportional weights of inverse secant and cosecant -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

def rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation : CalculusRule := { rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution with
  id := "integration.rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation"
  legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:7"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "d") (.int 0)] }

theorem rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
     : SubstitutionHoldsForAllExponents I P rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation.x rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation.conditions rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation.body rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation.result
      rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation.integrals rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))
    fun env hc hb v => .app2 _ (.pow (.proportional_linear_of_affine_substitution K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero]
          at this
        linear_combination this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero]
          at this
        ring)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))


theorem rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation_holds_real :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation .real :=
  rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation_holds_of_laws PowerDerivativeLaws.real

theorem rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation_holds_complex :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionWithAffineRelation_holds_of_laws PowerDerivativeLaws.complex

def rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation : CalculusRule := { rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution with
  id := "integration.rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation"
  legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:8"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "d") (.int 0)] }

theorem rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
     : SubstitutionHoldsForAllExponents I P rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation.x rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation.conditions rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation.body rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation.result
      rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation.integrals rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))
    fun env hc hb v => .app2 _ (.pow (.proportional_linear_of_affine_substitution K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero]
          at this
        linear_combination this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero]
          at this
        ring)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))


theorem rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation_holds_real :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation .real :=
  rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation_holds_of_laws PowerDerivativeLaws.real

theorem rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation_holds_complex :
    CalculusRule.HoldsForAllExponents rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionWithAffineRelation_holds_of_laws PowerDerivativeLaws.complex

end OSR.Rubi
