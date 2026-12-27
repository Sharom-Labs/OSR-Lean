module

public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules030To047ByRewriting -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Refutations

/-! # A vanishing constant base does not acquire a symbolic power -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- At `d = u = 1` and the other coefficients zero, the input has a value near `x = 1`.
The printed factor has the symbolic power of a zero constant, which principal values do not define. -/
theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_not_holds_complex : ¬rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.HoldsForAllExponents
  .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℂ) (hu : u ≠ 0) : PowerExtension.complex.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExtension.complex.pow 0 2 = 0 := by rw [PowerDerivativeLaws.complex.pow_two]; simp
  have hcs : ∀ c ∈ rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, Toolkit.oneMinusASquared, Toolkit.conditionPIsZeroOrCoefficientRelation,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : FieldInterpretation.complex.fnDefined .arctanh 0 := by simp [FieldInterpretation.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.body := by
    filter_upwards [hx0] with x h0
    simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, DefinedWithPowers, evalWithPowers, env, Function.update, hp x
      h0, ha]
  have hK : rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, Toolkit.oneMinusASquared, Toolkit.conditionPIsZeroOrCoefficientRelation, env, e2]
  have hI := (((h.reduction_at rfl env hK hcs 1 hF).2 (fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
    (Function.update env "x" 1) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, DefinedWithPowers, evalWithPowers, env, assignmentWithIntegralValues, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

end OSR.Rubi
