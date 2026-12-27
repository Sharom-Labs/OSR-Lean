module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_05.StatedRules001To031
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Hyperbolic integral reductions: only the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction with
  id := "integration.rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

noncomputable def rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction.heads

theorem rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))) (by simp [rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions])
    by_cases hd : env "d" = 0
    · have hc₀ := hcd.resolve_right (not_not.mpr hd)
      simp [rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers, hd, hc₀]
    · simpa [rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "c") hd t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hb, _⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cosh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp.self_of_nhds)
  rw [sub_eq_add_neg] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const (b⁻¹)).fun_add
    (h1.const_mul (-(d * b⁻¹)))).fun_add (h2.const_mul (-(f * m * b⁻¹))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions.heads rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions.heads rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction with
  id := "integration.rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

noncomputable def rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction.heads

theorem rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))) (by simp [rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions])
    by_cases hd : env "d" = 0
    · have hc₀ := hcd.resolve_right (not_not.mpr hd)
      simp [rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers, hd, hc₀]
    · simpa [rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "c") hd t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hm1, hf, _⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sinh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const ((m + 1)⁻¹ * f⁻¹)).fun_add
    (h1.const_mul (-(d * ((m + 1)⁻¹ * f⁻¹))))).fun_add
      (h2.const_mul (-(b * ((m + 1)⁻¹ * f⁻¹)))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions.heads rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions.heads rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction with
  id := "integration.rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

noncomputable def rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction.heads

theorem rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))) (by simp [rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions])
    by_cases hd : env "d" = 0
    · have hc₀ := hcd.resolve_right (not_not.mpr hd)
      simp [rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers, hd, hc₀]
    · simpa [rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "c") hd t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hb, _⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sinh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp.self_of_nhds)
  rw [sub_eq_add_neg] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const (b⁻¹)).fun_add
    (h1.const_mul (-(d * b⁻¹)))).fun_add (h2.const_mul (-(f * m * b⁻¹))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions.heads rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions.heads rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction with
  id := "integration.rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

noncomputable def rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction.heads

theorem rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))) (by simp [rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions])
    by_cases hd : env "d" = 0
    · have hc₀ := hcd.resolve_right (not_not.mpr hd)
      simp [rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers, hd, hc₀]
    · simpa [rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "c") hd t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions, rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hm1, hf, _⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cosh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const ((m + 1)⁻¹ * f⁻¹)).fun_add
    (h1.const_mul (-(d * ((m + 1)⁻¹ * f⁻¹))))).fun_add
      (h2.const_mul (-(b * ((m + 1)⁻¹ * f⁻¹)))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions.heads rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions.heads rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

end OSR.Rubi
