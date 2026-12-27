module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Power substitutions with the integer ratio actually used -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio : CalculusRule := { rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution with
  id := "integration.rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:9"
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))] }

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio.x rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio.conditions rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio.body rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio.result
      rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio.integrals rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => K.env_ne_zero_of_int_div_condition (hc _ (List.mem_singleton_self _)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv
      (hc _ (List.mem_singleton_self _)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio_holds_real : rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio_holds_complex : rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

def rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio : CalculusRule := { rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution with
  id := "integration.rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:64"
  conditions := [.int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))] }

theorem rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio.x rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio.conditions rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio.body rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio.result
      rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio.integrals rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 0) rfl))).1)
    fun env hc v hv => .mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    trivial rfl))) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio_holds_real : rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio_holds_complex : rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end OSR.Rubi
