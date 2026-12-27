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
def rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction with
  id := "integration.rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction.heads

theorem rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (_hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.conditions rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.body
      rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.result rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions, rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e1, hP⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := (((hP.fun_mul ((hasDerivAt_comp_affine_of_forall hs a b t).const_mul (1 * b⁻¹))).fun_mul
    hG).fun_add (hΦ1.const_mul (-d * b⁻¹))).fun_add (hΦ2.const_mul (-f * m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.heads rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.heads rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction with
  id := "integration.rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction.heads

theorem rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (_hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.conditions rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.body
      rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.result rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions, rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hm : m + 1 ≠ 0 := hcs.1
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e1, hP⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hP.fun_mul (hasDerivAt_comp_affine_of_forall hc a b t)).fun_mul hG).mul_const
    ((m + 1)⁻¹ * f⁻¹)).fun_add (hΦ1.const_mul (-d * ((m + 1)⁻¹ * f⁻¹)))).fun_add
    (hΦ2.const_mul (b * ((m + 1)⁻¹ * f⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.heads rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions.heads rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction with
  id := "integration.rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction.heads

theorem rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (_hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.conditions rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.body
      rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.result rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions, rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e1, hP⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := (((hP.fun_mul ((hasDerivAt_comp_affine_of_forall hc a b t).const_mul (-1 * b⁻¹))).fun_mul
    hG).fun_add (hΦ1.const_mul (d * b⁻¹))).fun_add (hΦ2.const_mul (f * m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.heads rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.heads rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction with
  id := "integration.rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction.heads

theorem rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (_hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.conditions rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.body
      rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.result rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions, rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hm : m + 1 ≠ 0 := hcs.1
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e1, hP⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hP.fun_mul (hasDerivAt_comp_affine_of_forall hs a b t)).fun_mul hG).mul_const
    ((m + 1)⁻¹ * f⁻¹)).fun_add (hΦ1.const_mul (-d * ((m + 1)⁻¹ * f⁻¹)))).fun_add
    (hΦ2.const_mul (-b * ((m + 1)⁻¹ * f⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.heads rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions.heads rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

end OSR.Rubi
