module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ChainRuleSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_neg_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_add_two
open OSR OSR.Calculus Filter Topology

theorem rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real_integer_exponents : rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_oneOverX rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body (rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions[0]! ∈ rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions by simp [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have gn := guards _ (show rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions[2]! ∈ rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions by simp [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have gnegative := guards _ (show rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions[3]! ∈ rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions by simp [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, FieldInterpretation.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions[4]! ∈ rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions by simp [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  simp [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, Defined, eval, FieldInterpretation.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring

theorem rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real_integer_exponents : rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_oneOverX rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body (rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions[0]! ∈ rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions by simp [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have gn := guards _ (show rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions[2]! ∈ rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions by simp [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have gnegative := guards _ (show rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions[3]! ∈ rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions by simp [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, FieldInterpretation.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions[4]! ∈ rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions by simp [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  simp [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, Defined, eval, FieldInterpretation.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.x rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.result
      rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => add_one_ne_zero_of_ne_neg_one_condition (hc _
  (List.mem_of_getElem? (i := 1) rfl)))
    fun env hc v hv => .mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)))))) (.var rfl) (by
    decide))

theorem rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .real :=
  rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.x rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.result
      rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => add_one_ne_zero_of_ne_neg_one_condition (hc _
  (List.mem_of_getElem? (i := 1) rfl)))
    fun env hc v hv => .mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)))))) (.var rfl) (by
    decide))

theorem rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .real :=
  rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi
