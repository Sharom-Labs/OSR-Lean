module

public import OSR.Rubi.Chapter04.Section04_07_07.ProofsRule018ExpTimesCscPowerReduction -- shake: keep (proof discovery)
public import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules015To017OfExp -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.SampleValues
import OSR.Toolkit.Trigonometric

/-! # A stationary trigonometric or hyperbolic argument makes the reduction singular -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With `F = 2`, `b = c = 1`, `d = 0`, `n = 3`, and `a = e = 0`, the integrand
has a value near `x = 0`, but the reduction divides by `e`. -/
theorem rubi04_07_07Rule017ExpTimesSecPowerReduction_not_holds_complex : ¬rubi04_07_07Rule017ExpTimesSecPowerReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 0 else if s = "n" then 3 else 0
  have hK : rubi04_07_07Rule017ExpTimesSecPowerReduction.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi04_07_07Rule017ExpTimesSecPowerReduction, env]
  have hcs : ∀ c ∈ rubi04_07_07Rule017ExpTimesSecPowerReduction.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    have hl : Complex.log 2 ≠ 0 := Toolkit.complex_log_two_ne_zero
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_07_07Rule017ExpTimesSecPowerReduction.body := by
    refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : (1 / Complex.cos 0) ≠ 0 := by simp
    have h3 := PowerDerivativeLaws.complex.int_defined _ (3) hz
    push_cast at h3
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.complex,
      ComplexFunctions.sec]
    exact ⟨h2, by simpa using h3⟩
  have h0 : ¬PowerExtension.complex.powDefined (0 : ℂ) (-1) := fun h => PowerDerivativeLaws.complex.ne_zero _ _ h rfl
  have h1 := ((h.reduction_at rfl env hK hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 0)
    (rubi04_07_07Rule017ExpTimesSecPowerReduction.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rubi04_07_07Rule017ExpTimesSecPowerReduction, List.mem_singleton] at hi
      subst hi
      simpa [rubi04_07_07Rule017ExpTimesSecPowerReduction] using (hasDerivAt_id' (0 : ℂ)).const_mul
        _)).1.self_of_nhds
  simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, h0, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff] at h1


/-- With `F = 2`, `b = c = 1`, `d = 1`, `n = 3`, and `a = e = 0`, the integrand
has a value near `x = 0`, but the reduction divides by `e`. -/
theorem rubi04_07_07Rule018ExpTimesCscPowerReduction_not_holds_complex : ¬rubi04_07_07Rule018ExpTimesCscPowerReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then 3 else 0
  have hK : rubi04_07_07Rule018ExpTimesCscPowerReduction.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi04_07_07Rule018ExpTimesCscPowerReduction, env]
  have hcs : ∀ c ∈ rubi04_07_07Rule018ExpTimesCscPowerReduction.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    have hl : Complex.log 2 ≠ 0 := Toolkit.complex_log_two_ne_zero
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_07_07Rule018ExpTimesCscPowerReduction.body := by
    refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hs : Complex.sin 1 ≠ 0 := Toolkit.complex_sin_one_ne_zero
    have hz : 1 / Complex.sin 1 ≠ 0 := one_div_ne_zero hs
    have h3 := PowerDerivativeLaws.complex.int_defined _ (3) hz
    push_cast at h3
    simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.complex,
      ComplexFunctions.csc]
    exact ⟨h2, hs, by simpa using h3⟩
  have h0 : ¬PowerExtension.complex.powDefined (0 : ℂ) (-1) := fun h => PowerDerivativeLaws.complex.ne_zero _ _ h rfl
  have h1 := ((h.reduction_at rfl env hK hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 0)
    (rubi04_07_07Rule018ExpTimesCscPowerReduction.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rubi04_07_07Rule018ExpTimesCscPowerReduction, List.mem_singleton] at hi
      subst hi
      simpa [rubi04_07_07Rule018ExpTimesCscPowerReduction] using (hasDerivAt_id' (0 : ℂ)).const_mul
        _)).1.self_of_nhds
  simp [rubi04_07_07Rule018ExpTimesCscPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, h0, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff] at h1


end OSR.Rubi
