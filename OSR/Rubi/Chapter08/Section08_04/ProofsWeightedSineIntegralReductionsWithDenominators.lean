module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_04.StatedRules001To031
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Trigonometric integral reductions: only the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction with
  id := "integration.rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

noncomputable def rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction.heads

theorem rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))) (by simp [rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions])
    by_cases hd : env "d" = 0
    · have hc₀ := hcd.resolve_right (not_not.mpr hd)
      simp [rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers, hd, hc₀]
    · simpa [rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "c") hd t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hb, _⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cos (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp.self_of_nhds)
  rw [sub_eq_add_neg] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const (-b⁻¹)).fun_add
    (h1.const_mul (d * b⁻¹))).fun_add (h2.const_mul (f * m * b⁻¹)) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions.heads rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions.heads rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction with
  id := "integration.rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

noncomputable def rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction.heads

theorem rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))) (by simp [rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions])
    by_cases hd : env "d" = 0
    · have hc₀ := hcd.resolve_right (not_not.mpr hd)
      simp [rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers, hd, hc₀]
    · simpa [rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "c") hd t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hm1, hf, _⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sin (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const ((m + 1)⁻¹ * f⁻¹)).fun_add
    (h1.const_mul (-(d * ((m + 1)⁻¹ * f⁻¹))))).fun_add
      (h2.const_mul (-(b * ((m + 1)⁻¹ * f⁻¹)))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions.heads rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions.heads rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction with
  id := "integration.rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

noncomputable def rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction.heads

theorem rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))) (by simp [rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions])
    by_cases hd : env "d" = 0
    · have hc₀ := hcd.resolve_right (not_not.mpr hd)
      simp [rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers, hd, hc₀]
    · simpa [rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "c") hd t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hb, _⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sin (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp.self_of_nhds)
  rw [sub_eq_add_neg] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const (b⁻¹)).fun_add
    (h1.const_mul (-(d * b⁻¹)))).fun_add (h2.const_mul (-(f * m * b⁻¹))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions.heads rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions.heads rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction with
  id := "integration.rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

noncomputable def rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction.heads

theorem rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))) (by simp [rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions])
    by_cases hd : env "d" = 0
    · have hc₀ := hcd.resolve_right (not_not.mpr hd)
      simp [rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers, hd, hc₀]
    · simpa [rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "c") hd t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions, rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hm1, hf, _⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cos (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const ((m + 1)⁻¹ * f⁻¹)).fun_add
    (h1.const_mul (-(d * ((m + 1)⁻¹ * f⁻¹))))).fun_add
      (h2.const_mul ((b * ((m + 1)⁻¹ * f⁻¹)))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions.heads rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions.heads rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

end OSR.Rubi
