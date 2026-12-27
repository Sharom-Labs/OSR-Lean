module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules052To069
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution.heads rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_linear (PowerDerivativeLaws.realWithHeads E) "d" "e" rfl rfl (List.mem_of_getElem? (i := 4) rfl)⟩

theorem rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution.heads rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule068FunctionOfLinearInLogOfLinearPowerSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_linear (PowerDerivativeLaws.complexWithHeads E) "d" "e" rfl rfl (List.mem_of_getElem? (i := 4) rfl)⟩

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.x rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.conditions rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.body rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.result
      rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.integrals rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "d" "e" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 8) rfl)))
    fun env hc hb v => .app2 _ (.pow (.proportional_linear_of_affine_substitution K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)))) (.var rfl) (by decide)) (.fn _
    (.cons (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
    (.pow .of_linear_substitution (.var rfl) (by decide))))))) .nil))

theorem rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.heads rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.heads], fun E _ =>
    rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.heads rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution.heads], fun E _ =>
    rubi08_01Rule069LinearPowerTimesFunctionOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

end OSR.Rubi
