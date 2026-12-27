module

public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule011XPowerTimesBinomialPowerTimesBinomialReduction
public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.Algebraic

/-! # Order-free reductions whose residual power meets the cut -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With `e = i`, `x = i`, `n = 1/2`, and `m = 0`, the source uses the integer
power of `e x = -1`; the residual integrand instead takes its square root. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_not_holds_complex :
    ¬rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then Complex.I else if s = "n" then
    1/2 else if s = "p" then -3 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionAETimesMPlusOneNonzero, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex]
    norm_num [Complex.I_ne_zero]
  have hF : ∀ᶠ v in 𝓝 Complex.I, DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionAETimesMPlusOneNonzero, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 Complex.I, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])
    exact ⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩, h0.mono fun x h =>
      Or.inl h⟩
  have hK : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionAETimesMPlusOneNonzero, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero, env, Complex.mem_slitPlane_iff]
  have hI := ((h.reduction_at rfl env hK hcs Complex.I hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionAETimesMPlusOneNonzero, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
    FieldInterpretation.complex, Function.update, Complex.I_mul_I] at hI
  exact hI.1.elim (by norm_num [Complex.mem_slitPlane_iff]) (Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num))

/-- With `e = i`, `x = i`, `n = 1/2`, and `m = 0`, the source uses the integer
power of `e x = -1`; the residual integrand instead takes its square root. -/
theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_not_holds_complex :
    ¬rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then Complex.I else if s = "n" then
    1/2 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex, Complex.I_ne_zero]
  have hF : ∀ᶠ v in 𝓝 Complex.I, DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 Complex.I, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])
    exact ⟨⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩, h0.mono fun x h =>
      Or.inl h⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
  have hK : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator, env, Complex.mem_slitPlane_iff]
  have hI := ((h.reduction_at rfl env hK hcs Complex.I hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
    FieldInterpretation.complex, Function.update, Complex.I_mul_I] at hI
  exact hI.1.elim (by norm_num [Complex.mem_slitPlane_iff]) (Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num))

end OSR.Rubi
