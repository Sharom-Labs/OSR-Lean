module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.StatedRules012To019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter08.Section08_06.ProofsRules001To017
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads, Heads.logGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads, Heads.logGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads, Heads.polyGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads, Heads.polyGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section OrderZeroRefutations

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def zeroOrderSample {𝕜 : Type} [Field 𝕜] (v : String) : 𝕜 :=
  if v = "n" then 0 else if v = "a" then -1 / 2 else if v = "c" then 2 else 1

private theorem real_near_zero : ∀ᶠ v in 𝓝 (0 : ℝ), -(1 / 4) < v ∧ v < 1 / 4 :=
  Ioo_mem_nhds (by norm_num) (by norm_num)

private theorem complex_near_zero : ∀ᶠ v in 𝓝 (0 : ℂ), -(1 / 4) < v.re ∧ v.re < 1 / 4 :=
  Complex.continuous_re.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))

private theorem zero_source_real {v : ℝ} (hl : -(1 / 4) < v) (hu : v < 1 / 4) :
    (-(1 / 2) + v) ∈ realPolyGammaDomain 0 := by
  refine Or.inl ⟨⟨0, by norm_num⟩, ?_⟩
  intro m e
  have he := congrArg id e
  cases m with
  | zero => norm_num at he; linarith
  | succ k => simp at he; have := Nat.cast_nonneg (α := ℝ) k; linarith

/-- At order zero the source is regular at `a + b*x = -1/2`, but the written neighboring order is not. -/
theorem rubi08_06Rule015PolygammaClosedForm_not_holds_real :
    ¬ rubi08_06Rule015PolygammaClosedForm.HoldsForAllExponentsWithHeads rubi08_06Rule015PolygammaClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have headLaw := Section08_06.PolyGammaDerivativeLaws.real (by simp [rubi08_06Rule015PolygammaClosedForm.heads]) hE
  have hdom (n z : ℝ) := headLaw.dom n z
  change ∀ n z, E.headDefined ⟨"rubi1", "PolyGamma"⟩ [n, z] ↔ z ∈ realPolyGammaDomain n at hdom
  have hD := (h.2 E hE)
  change rubi08_06Rule015PolygammaClosedForm.HoldsOnDomain _ _ _ _ rubi08_06Rule015PolygammaClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_06Rule015PolygammaClosedForm) rfl
    zeroOrderSample (0 : ℝ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi08_06Rule015PolygammaClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    norm_num [rubi08_06Rule015PolygammaClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff,
        show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by norm_num⟩]
  · filter_upwards [real_near_zero] with v hv
    have hs := zero_source_real hv.1 hv.2
    norm_num [rubi08_06Rule015PolygammaClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hdom, hs]
  · norm_num [rubi08_06Rule015PolygammaClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hdom, realPolyGammaDomain, Set.mem_ofPred_eq]
    intro k hk
    have h := congrArg id hk
    norm_num at h
    have := Nat.cast_nonneg (α := ℝ) k
    linarith

/-- At order zero the source is regular at `a + b*x = -1/2`, but the written neighboring order is not. -/
theorem rubi08_06Rule016LinearPowerTimesPolygammaReduction_not_holds_real :
    ¬ rubi08_06Rule016LinearPowerTimesPolygammaReduction.HoldsForAllExponentsWithHeads rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have headLaw := Section08_06.PolyGammaDerivativeLaws.real (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads]) hE
  have hdom (n z : ℝ) := headLaw.dom n z
  change ∀ n z, E.headDefined ⟨"rubi1", "PolyGamma"⟩ [n, z] ↔ z ∈ realPolyGammaDomain n at hdom
  have hD := (h.2 E hE)
  change rubi08_06Rule016LinearPowerTimesPolygammaReduction.HoldsOnDomain _ _ _ _ rubi08_06Rule016LinearPowerTimesPolygammaReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi08_06Rule016LinearPowerTimesPolygammaReduction) rfl
    zeroOrderSample (0 : ℝ) ?_ ?_ (rubi08_06Rule016LinearPowerTimesPolygammaReduction.integrals[0]) List.mem_cons_self ?_ hD
  · intro c hc
    simp only [rubi08_06Rule016LinearPowerTimesPolygammaReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      norm_num [rubi08_06Rule016LinearPowerTimesPolygammaReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff,
        show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by norm_num⟩]
  · filter_upwards [real_near_zero] with v hv
    have hs := zero_source_real hv.1 hv.2
    have hw : 0 < (2 + v : ℝ) := by linarith
    norm_num [rubi08_06Rule016LinearPowerTimesPolygammaReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hdom, hs, hw]
  · norm_num [rubi08_06Rule016LinearPowerTimesPolygammaReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hdom, realPolyGammaDomain, Set.mem_ofPred_eq]
    intro k hk
    have h := congrArg id hk
    norm_num at h
    have := Nat.cast_nonneg (α := ℝ) k
    linarith

private theorem zero_source_complex {v : ℂ} (hl : -(1 / 4) < v.re) (hu : v.re < 1 / 4) :
    (-(1 / 2) + v) ∈ polyGammaDomain 0 := by
  refine Or.inl ⟨⟨0, by norm_num⟩, ?_⟩
  intro m e
  have he := congrArg Complex.re e
  cases m with
  | zero => norm_num at he; linarith
  | succ k => simp at he; have := Nat.cast_nonneg (α := ℝ) k; linarith

/-- At order zero the source is regular at `a + b*x = -1/2`, but the written neighboring order is not. -/
theorem rubi08_06Rule015PolygammaClosedForm_not_holds_complex :
    ¬ rubi08_06Rule015PolygammaClosedForm.HoldsForAllExponentsWithHeads rubi08_06Rule015PolygammaClosedForm.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have headLaw := Section08_06.PolyGammaDerivativeLaws.complex (by simp [rubi08_06Rule015PolygammaClosedForm.heads]) hE
  have hdom (n z : ℂ) := headLaw.dom n z
  change ∀ n z, E.headDefined ⟨"rubi1", "PolyGamma"⟩ [n, z] ↔ z ∈ polyGammaDomain n at hdom
  have hD := (h.2 E hE).2.2
  change rubi08_06Rule015PolygammaClosedForm.HoldsOnDomain _ _ _ _ rubi08_06Rule015PolygammaClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_06Rule015PolygammaClosedForm) rfl
    zeroOrderSample (0 : ℂ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi08_06Rule015PolygammaClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    norm_num [rubi08_06Rule015PolygammaClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff,
        show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (0 : ℂ) = k from ⟨0, by norm_num⟩]
  · filter_upwards [complex_near_zero] with v hv
    have hs := zero_source_complex hv.1 hv.2
    norm_num [rubi08_06Rule015PolygammaClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hdom, hs]
  · norm_num [rubi08_06Rule015PolygammaClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hdom, polyGammaDomain, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff]
    intro k hk
    have h := congrArg Complex.re hk
    norm_num at h
    have := Nat.cast_nonneg (α := ℝ) k
    linarith

/-- At order zero the source is regular at `a + b*x = -1/2`, but the written neighboring order is not. -/
theorem rubi08_06Rule016LinearPowerTimesPolygammaReduction_not_holds_complex :
    ¬ rubi08_06Rule016LinearPowerTimesPolygammaReduction.HoldsForAllExponentsWithHeads rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have headLaw := Section08_06.PolyGammaDerivativeLaws.complex (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads]) hE
  have hdom (n z : ℂ) := headLaw.dom n z
  change ∀ n z, E.headDefined ⟨"rubi1", "PolyGamma"⟩ [n, z] ↔ z ∈ polyGammaDomain n at hdom
  have hD := (h.2 E hE).2.2
  change rubi08_06Rule016LinearPowerTimesPolygammaReduction.HoldsOnDomain _ _ _ _ rubi08_06Rule016LinearPowerTimesPolygammaReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi08_06Rule016LinearPowerTimesPolygammaReduction) rfl
    zeroOrderSample (0 : ℂ) ?_ ?_ (rubi08_06Rule016LinearPowerTimesPolygammaReduction.integrals[0]) List.mem_cons_self ?_ hD
  · intro c hc
    simp only [rubi08_06Rule016LinearPowerTimesPolygammaReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      norm_num [rubi08_06Rule016LinearPowerTimesPolygammaReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff,
        show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (0 : ℂ) = k from ⟨0, by norm_num⟩]
  · filter_upwards [complex_near_zero] with v hv
    have hs := zero_source_complex hv.1 hv.2
    have hw : 0 < 2 + v.re := by linarith
    norm_num [rubi08_06Rule016LinearPowerTimesPolygammaReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hdom, hs, hw]
  · norm_num [rubi08_06Rule016LinearPowerTimesPolygammaReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hdom, polyGammaDomain, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff]
    intro k hk
    have h := congrArg Complex.re hk
    norm_num at h
    have := Nat.cast_nonneg (α := ℝ) k
    linarith

end OrderZeroRefutations

end OSR.Rubi
