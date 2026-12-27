module

public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules043To045OfXPowerAndQuadraticBinomialPower -- shake: keep (older rule theorems are part of this layout entry)
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.Algebraic

/-! # Splitting the numerator can change the cut of a varying power -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- At `e = i`, `x = -1`, and `m = 1/2` the source power is `(-i)^(1/2)`.
The new integrand requires `x^(1/2)`, whose varying base is on the cut. -/
theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_not_holds_complex :
    ¬rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then Complex.I else
    if s = "m" then 1 / 2 else if s = "c" then 1 else 0
  have hcs : ∀ c ∈ rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.body := by
    simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update, Toolkit.linearExpression, Toolkit.powerPOfAPlusBTimesXSquared, Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared]
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℂ), Complex.I * x ∈ Complex.slitPlane :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨h0.mono fun x h => Or.inl h, Eventually.of_forall fun x =>
      Or.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩⟩
  have hK : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, Toolkit.variableTimesPowerMOfE, Toolkit.linearExpression, Toolkit.powerPOfAPlusBTimesXSquared, Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared, Toolkit.exponentPlusOne, env, Complex.mem_slitPlane_iff]
  have hI := ((h.reduction_at rfl env hK hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update, Toolkit.linearExpression, Toolkit.powerPOfAPlusBTimesXSquared, Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared] at hI
  rcases hI.1 with h | h
  · simp [Complex.mem_slitPlane_iff] at h
    linarith
  · exact Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num) h

end OSR.Rubi
