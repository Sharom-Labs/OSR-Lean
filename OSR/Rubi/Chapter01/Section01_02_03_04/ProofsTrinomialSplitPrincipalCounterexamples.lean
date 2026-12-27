module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRule033XPowerTimesBinomialTimesTrinomialPowerReduction -- shake: keep (older rule theorems are part of this layout entry)
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRule037XPowerTimesBinomialTimesTrinomialPowerReduction -- shake: keep (older rule theorems are part of this layout entry)
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.Algebraic

/-! # Splitting a trinomial reduction can move a varying power onto its cut -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] ConditionHoldsWithPowers DefinedWithPowers evalWithPowers PowerExtension.complex
  FieldInterpretation.complex Function.update Toolkit.variableTimesPowerMOfF Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  Toolkit.powerPOfTrinomialInXPowerN Toolkit.xPower Toolkit.mPlusNExpression

/-- For `f = i`, `m = 1/2` and `x = -1`, the source power is `(-i)^(1/2)`, but the
split integrand takes the square root of `x` on the cut. -/
theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_not_holds_complex : ¬rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then Complex.I else if s = "m" then 1/2 else if s = "b" then
    1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then -2 else 0
  have hcs : ∀ c ∈ rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env]
    exact ⟨⟨1, (intValue?_eq_some_iff _ _).2 (by simp)⟩, -2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.body := by
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℂ), Complex.I * x ∈ Complex.slitPlane :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨⟨h0.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr
      ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, -2, by norm_num⟩⟩
  have hK : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env, Complex.mem_slitPlane_iff, Toolkit.variableTimesPowerMOfF, Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN, Toolkit.powerPOfTrinomialInXPowerN, Toolkit.xPower, Toolkit.mPlusNExpression]
  have hI := ((h.reduction_at rfl env hK hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env] at hI
  exact hI.1.elim (by norm_num [Complex.mem_slitPlane_iff]) (Toolkit.not_intCast_of_not_dvd (1) 2 (by norm_num) (by norm_num))

/-- For `f = i`, `m = -3/2` and `x = -1`, the source power is `(-i)^(-3/2)`, but the
split integrand takes `x^(-3/2)` on the cut. -/
theorem rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_not_holds_complex : ¬rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then Complex.I else if s = "m" then -3/2 else if s = "b"
    then 1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then 1 else 0
  have hcs : ∀ c ∈ rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env]
    exact ⟨⟨1, (intValue?_eq_some_iff _ _).2 (by simp)⟩, by norm_num, 1, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.body := by
    simp [rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℂ), Complex.I * x ∈ Complex.slitPlane :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨⟨h0.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr
      ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩
  have hK : rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env, Complex.mem_slitPlane_iff, Toolkit.variableTimesPowerMOfF, Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN, Toolkit.powerPOfTrinomialInXPowerN, Toolkit.xPower, Toolkit.mPlusNExpression]
  have hI := ((h.reduction_at rfl env hK hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env] at hI
  exact hI.1.elim (by norm_num [Complex.mem_slitPlane_iff]) (Toolkit.not_intCast_of_not_dvd (-3) 2 (by norm_num) (by norm_num))

end OSR.Rubi
