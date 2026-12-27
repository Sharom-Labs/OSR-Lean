module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_04.StatedRules001To031
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegralFunctionsAffine

@[expose] public section
noncomputable section

/-! # Trigonometric integral reductions: only the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction with
  id := "integration.rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction.heads

theorem rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.conditions rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.body
      rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.result rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions, rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.heads rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.heads rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule009XPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction with
  id := "integration.rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction.heads

theorem rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.conditions rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.body
      rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.result rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions, rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.heads rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.heads rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule010XPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction with
  id := "integration.rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction.heads

theorem rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (_hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (_hc : ∀ z, HasDerivAt I.cos (-I.sin z) z) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.conditions rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.body
      rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.result rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions, rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hm, hb⟩ := hcs
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e, hP⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hD.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((((hasDerivAt_const_add_const_mul_id a b t).fun_mul hP).fun_mul (hG.fun_pow 2)).mul_const
    ((m + 1)⁻¹ * b⁻¹))).fun_add (hΦ1.const_mul (-2 * (m + 1)⁻¹))).fun_add
    (hΦ2.const_mul ((b * c + -(a * d)) * m * ((m + 1)⁻¹ * b⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e, ← hf]
  push_cast
  field_simp
  ring

theorem rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.heads rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.sinIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos⟩

theorem rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions.heads rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.sinIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction with
  id := "integration.rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction.heads

theorem rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (_hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (_hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (_h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.conditions rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.body
      rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.result rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions, rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hm, hb⟩ := hcs
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e, hP⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hD.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((((hasDerivAt_const_add_const_mul_id a b t).fun_mul hP).fun_mul (hG.fun_pow 2)).mul_const
    ((m + 1)⁻¹ * b⁻¹))).fun_add (hΦ1.const_mul (-2 * (m + 1)⁻¹))).fun_add
    (hΦ2.const_mul ((b * c + -(a * d)) * m * ((m + 1)⁻¹ * b⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e, ← hf]
  push_cast
  field_simp
  ring

theorem rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.heads rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions.heads rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

end OSR.Rubi
