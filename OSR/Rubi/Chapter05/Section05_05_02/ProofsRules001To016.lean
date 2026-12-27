module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules001To016
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter05.Section05_05.Lemmas
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.5.2 #5: rewriting as the same integral. -/
theorem rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated.conditions
      rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated.body rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated.result
      rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated_holds_real : rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated_holds_complex : rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule005PowerOfLinearInArcsecOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.5.2 #6: rewriting as the same integral. -/
theorem rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated.conditions
      rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated.body rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated.result
      rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated_holds_real : rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated_holds_complex : rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule006PowerOfLinearInArccscOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.5.2 #13: rewriting as the same integral. -/
theorem rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated.conditions
      rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated.body rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated.result
      rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated_holds_real : rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated_holds_complex : rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule013LinearPowerTimesPowerOfLinearInArcsecOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.5.2 #14: rewriting as the same integral. -/
theorem rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated.conditions
      rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated.body rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated.result
      rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated_holds_real : rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated_holds_complex : rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule014LinearPowerTimesPowerOfLinearInArccscOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 5.5.2 #15: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_real : rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.conditions
    rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.body rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.result
      rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_arccos_eq, Section05_05.real_arccos_defined_iff] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 5.5.2 #16: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_real : rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.conditions
    rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.body rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.result
      rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_arcsin_eq, Section05_05.real_arcsin_defined_iff] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_05_02Rule003PowerOfLinearInArcsecOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_05_02Rule004PowerOfLinearInArccscOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.x rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.conditions rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.body rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.result
      rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.integrals rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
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
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution .real :=
  rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule007LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.x rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.conditions rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.body rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.result
      rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.integrals rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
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
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution .real :=
  rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule008LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.x rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.conditions rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.body rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.result
      rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.integrals rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution .real :=
  rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule011LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.x rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.conditions rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.body rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.result
      rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.integrals rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution .real :=
  rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_02Rule012LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_05_02Rule001ArcsecOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule001ArcsecOfLinearReduction.conditions rubi05_05_02Rule001ArcsecOfLinearReduction.body rubi05_05_02Rule001ArcsecOfLinearReduction.result rubi05_05_02Rule001ArcsecOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_05_02Rule001ArcsecOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_05_02Rule001ArcsecOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hr1 : (1 + -1 * 1 * ((c + d * x) ^ 2)⁻¹ : 𝕜) = 1 + -(c + d * x)⁻¹ ^ 2 := by
    simp only [inv_pow]
    ring
  simp only [hr1]
  have hn1 : 1 - (c + d * x)⁻¹ ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_inv_linear ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2) H2 (fun h => H3
          (by linear_combination h)) (by ring)
  have hn2 : (c + d * x) ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_eq_inv (fun h => H3 (by linear_combination h)) hn1
      (by ring)
  have hn3 : c + d * x - 1 ≠ 0 := fun h => hn2 (by linear_combination (c + d * x + 1) * h)
  have hn4 : c + d * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : c + d * x + 1 ≠ 0 := fun h => hn2 (by linear_combination (c + d * x - 1) * h)
  have hn6 : 1 + -(c + d * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x)⁻¹ ^ 2 = ((c + d * x - 1) * (c + d * x + 1)) / ((c + d
        * x) ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (pow_ne_zero _ H3)
  have hn7 : (c + d * x) * I.root (1 + -(c + d * x)⁻¹ ^ 2) 2 ≠ 0 := by
    rw [show (c + d * x) * I.root (1 + -(c + d * x)⁻¹ ^ 2) 2 = I.root (1 + -(c + d * x)⁻¹ ^ 2) 2
        * (c + d * x) by ring]
    exact mul_ne_zero ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
        ((ic.arccos_iff _).1 H4))) hn6)) (H3)
  refine ⟨⟨⟨pow_ne_zero 2 H3, (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
      ((ic.arccos_iff _).1 H4)))⟩, hn7⟩, ⟨⟨⟨H3, H4⟩, H2⟩, fun _ => FunctionHasDerivativeAt.arccos ic H4 hn1 rfl⟩,
      ?_⟩
  have hx1 : I.root (1 + -(c + d
      * x)⁻¹ ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H4))) hn6)
  generalize I.fn .arccos (c + d * x)⁻¹ = X1 at *
  generalize I.root (1 + -(c + d * x)⁻¹ ^ 2) 2 = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi05_05_02Rule001ArcsecOfLinearReduction_holds_real : rubi05_05_02Rule001ArcsecOfLinearReduction.HoldsForAllExponents .real := rubi05_05_02Rule001ArcsecOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi05_05_02Rule001ArcsecOfLinearReduction_holds_complex : rubi05_05_02Rule001ArcsecOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_05_02Rule001ArcsecOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi05_05_02Rule002ArccscOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule002ArccscOfLinearReduction.conditions rubi05_05_02Rule002ArccscOfLinearReduction.body rubi05_05_02Rule002ArccscOfLinearReduction.result rubi05_05_02Rule002ArccscOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_05_02Rule002ArccscOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_05_02Rule002ArccscOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hr1 : (1 + -1 * 1 * ((c + d * x) ^ 2)⁻¹ : 𝕜) = 1 + -(c + d * x)⁻¹ ^ 2 := by
    simp only [inv_pow]
    ring
  simp only [hr1]
  have hn1 : 1 - (c + d * x)⁻¹ ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_inv_linear ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2) H2 (fun h => H3
          (by linear_combination h)) (by ring)
  have hn2 : (c + d * x) ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_eq_inv (fun h => H3 (by linear_combination h)) hn1
      (by ring)
  have hn3 : c + d * x - 1 ≠ 0 := fun h => hn2 (by linear_combination (c + d * x + 1) * h)
  have hn4 : c + d * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : c + d * x + 1 ≠ 0 := fun h => hn2 (by linear_combination (c + d * x - 1) * h)
  have hn6 : 1 + -(c + d * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x)⁻¹ ^ 2 = ((c + d * x - 1) * (c + d * x + 1)) / ((c + d
        * x) ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (pow_ne_zero _ H3)
  have hn7 : (c + d * x) * I.root (1 + -(c + d * x)⁻¹ ^ 2) 2 ≠ 0 := by
    rw [show (c + d * x) * I.root (1 + -(c + d * x)⁻¹ ^ 2) 2 = I.root (1 + -(c + d * x)⁻¹ ^ 2) 2
        * (c + d * x) by ring]
    exact mul_ne_zero ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (ic.arcsin_root _ H4)) hn6)) (H3)
  refine ⟨⟨⟨pow_ne_zero 2 H3, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
      (ic.arcsin_root _ H4))⟩, hn7⟩, ⟨⟨⟨H3, H4⟩, H2⟩, fun _ => FunctionHasDerivativeAt.arcsin ic H4 hn1 rfl⟩, ?_⟩
  have hx1 : I.root (1 + -(c + d
      * x)⁻¹ ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H4)) hn6)
  generalize I.fn .arcsin (c + d * x)⁻¹ = X1 at *
  generalize I.root (1 + -(c + d * x)⁻¹ ^ 2) 2 = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi05_05_02Rule002ArccscOfLinearReduction_holds_real : rubi05_05_02Rule002ArccscOfLinearReduction.HoldsForAllExponents .real := rubi05_05_02Rule002ArccscOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi05_05_02Rule002ArccscOfLinearReduction_holds_complex : rubi05_05_02Rule002ArccscOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_05_02Rule002ArccscOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
