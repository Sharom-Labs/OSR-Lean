module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules036To052
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.conditions rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.body rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.result rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.integrals rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ⟨(env "v1")⁻¹, env "v1", ?_⟩
  have h1 : env "v1" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.ne (.var "v1") (.int 0)) (by simp [rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution])
  have h2 : ∀ v, env "v1" * v * (env "v1")⁻¹ = v := fun v => by field_simp
  simp [rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "v1") t, by tauto, ?_⟩
  field_simp

theorem rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.heads rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.heads], fun E _ => rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.heads rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.heads], fun E _ => rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.x rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.conditions rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.body rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.result
      rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.integrals rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "v0" "v1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 3) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.proportional_linear_of_affine_substitution K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    .of_linear_substitution))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    .of_linear_substitution))) (.var rfl) (by decide))

theorem rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.heads rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.heads], fun E _ =>
    rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.heads rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.heads], fun E _ =>
    rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

end OSR.Rubi
