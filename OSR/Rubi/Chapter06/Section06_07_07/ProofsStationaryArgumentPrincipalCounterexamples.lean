module

public import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule007WithExp -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.SampleValues

/-! # A stationary trigonometric or hyperbolic argument makes the reduction singular -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, and `a = e = 0`, the integrand
has a value near `x = 0`, but the reduction divides by `e`. -/
theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_complex : ¬rubi06_07_07Rule007ExpTimesSinhPowerReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  have hK : rubi06_07_07Rule007ExpTimesSinhPowerReduction.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi06_07_07Rule007ExpTimesSinhPowerReduction, env]
  have hcs : ∀ c ∈ rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    have hl : Complex.log 2 ≠ 0 := Toolkit.complex_log_two_ne_zero
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi06_07_07Rule007ExpTimesSinhPowerReduction.body := by
    refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : Complex.sinh 1 ≠ 0 := Section06_07_07.complex_sinh_one_ne_zero
    have h3 := PowerDerivativeLaws.complex.int_defined _ (-3) hz
    push_cast at h3
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.complex]
    exact ⟨h2, h3⟩
  have h0 : ¬PowerExtension.complex.powDefined (0 : ℂ) (-1) := fun h => PowerDerivativeLaws.complex.ne_zero _ _ h rfl
  have h1 := ((h.reduction_at rfl env hK hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 0)
    (rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_singleton] at hi
      subst hi
      simpa [rubi06_07_07Rule007ExpTimesSinhPowerReduction] using (hasDerivAt_id' (0 : ℂ)).const_mul
        _)).1.self_of_nhds
  simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, h0, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff] at h1


end OSR.Rubi
