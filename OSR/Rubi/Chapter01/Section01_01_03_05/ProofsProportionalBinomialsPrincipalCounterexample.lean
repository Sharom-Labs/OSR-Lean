module

public import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRule012ThreeBinomialPowersExpansion -- shake: keep (older rule theorems are part of this layout entry)
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.Algebraic

/-! # Proportional binomials need not share a complex power chart -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- At `x = 1`, the source uses `(-2)^(-1)` and `(2i)^(-3/2)`.
The residual integral instead takes `(-2)^(-5/2)` on the cut of a varying base. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_not_holds_complex : ¬rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.HoldsForAllExponents .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "c" ∨ s = "d" then Complex.I else if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    exact ⟨⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.binomialPowerPPlusQTimesBinomialPowerR, Toolkit.powerOfBinomialInXPowerN]
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h2 : ∀ᶠ x in 𝓝 (1 : ℂ), 1 + x ∈ Complex.slitPlane :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h3 : ∀ᶠ x in 𝓝 (1 : ℂ), Complex.I + Complex.I * x ∈ Complex.slitPlane :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨⟨⟨h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inr
      ⟨fun h0 => Complex.slitPlane_ne_zero h (by linear_combination -h0), -1, by norm_num⟩⟩,
      h1.mono fun x h => Or.inl h, h3.mono fun x h => Or.inl h⟩, h1.mono fun x h => Or.inl h⟩
  have hK : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.quotientDByBPowerQ, Toolkit.binomialPowerPPlusQTimesBinomialPowerR, Toolkit.powerOfBinomialInXPowerN, Toolkit.quotientOfVariables, env, Complex.cpow_neg_one, Complex.mem_slitPlane_iff]
  have hI := ((h.reduction_at rfl env hK hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.binomialPowerPPlusQTimesBinomialPowerR, Toolkit.powerOfBinomialInXPowerN] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff])
    (Toolkit.not_intCast_of_not_dvd (-5) 2 (by norm_num) (by norm_num))

end OSR.Rubi
