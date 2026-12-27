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

/-! # Rubi section 8.4: proofs (core v2 layout, docs/core-v2.md)

Integrations by parts with `SinIntegral` or `CosIntegral` at `a + b x`.  In the rules with `CosIntegral`
the argument is nonzero wherever the integrand is defined, so the remaining integrand, which
divides by it, is defined there too. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi08_04Rule001SinIntegralClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_04Rule001SinIntegralClosedForm.conditions rubi08_04Rule001SinIntegralClosedForm.body rubi08_04Rule001SinIntegralClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_04Rule001SinIntegralClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul hG).mul_const b⁻¹).fun_add
    (((hasDerivAt_comp_affine_of_forall hc a b t)).const_mul (1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  field_simp
  ring

theorem rubi08_04Rule001SinIntegralClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule001SinIntegralClosedForm.heads rubi08_04Rule001SinIntegralClosedForm .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule001SinIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.sinIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos⟩

theorem rubi08_04Rule001SinIntegralClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule001SinIntegralClosedForm.heads rubi08_04Rule001SinIntegralClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule001SinIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.sinIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos⟩

theorem rubi08_04Rule002CosIntegralClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_04Rule002CosIntegralClosedForm.conditions rubi08_04Rule002CosIntegralClosedForm.body rubi08_04Rule002CosIntegralClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_04Rule002CosIntegralClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul hG).mul_const b⁻¹).fun_add
    (((hasDerivAt_comp_affine_of_forall hs a b t)).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  field_simp
  ring

theorem rubi08_04Rule002CosIntegralClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule002CosIntegralClosedForm.heads rubi08_04Rule002CosIntegralClosedForm .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule002CosIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule002CosIntegralClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule002CosIntegralClosedForm.heads rubi08_04Rule002CosIntegralClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule002CosIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_04Rule006LinearPowerTimesCosIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule006LinearPowerTimesCosIntegralReduction.conditions rubi08_04Rule006LinearPowerTimesCosIntegralReduction.body
      rubi08_04Rule006LinearPowerTimesCosIntegralReduction.result rubi08_04Rule006LinearPowerTimesCosIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule006LinearPowerTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hm, hd, -, hb⟩ := hcs
  have hm : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬a + b * v = 0 ∨ P.powDefined (a + b * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  obtain ⟨e, hP⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((hP.fun_mul hG).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add (hΦ.const_mul (-b * ((m + 1)⁻¹ * d⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e]
  field_simp
  ring

theorem rubi08_04Rule006LinearPowerTimesCosIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule006LinearPowerTimesCosIntegralReduction.heads rubi08_04Rule006LinearPowerTimesCosIntegralReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule006LinearPowerTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule006LinearPowerTimesCosIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule006LinearPowerTimesCosIntegralReduction.heads rubi08_04Rule006LinearPowerTimesCosIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule006LinearPowerTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_04Rule007SinIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule007SinIntegralSquaredReduction.conditions rubi08_04Rule007SinIntegralSquaredReduction.body
      rubi08_04Rule007SinIntegralSquaredReduction.result rubi08_04Rule007SinIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule007SinIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul (hG.fun_pow 2)).mul_const b⁻¹).fun_add (hΦ.const_mul (-2))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  push_cast
  field_simp
  ring

theorem rubi08_04Rule007SinIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule007SinIntegralSquaredReduction.heads rubi08_04Rule007SinIntegralSquaredReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule007SinIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.sinIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos⟩

theorem rubi08_04Rule007SinIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule007SinIntegralSquaredReduction.heads rubi08_04Rule007SinIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule007SinIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.sinIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos⟩

theorem rubi08_04Rule008CosIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule008CosIntegralSquaredReduction.conditions rubi08_04Rule008CosIntegralSquaredReduction.body
      rubi08_04Rule008CosIntegralSquaredReduction.result rubi08_04Rule008CosIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule008CosIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul (hG.fun_pow 2)).mul_const b⁻¹).fun_add (hΦ.const_mul (-2))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  push_cast
  field_simp
  ring

theorem rubi08_04Rule008CosIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule008CosIntegralSquaredReduction.heads rubi08_04Rule008CosIntegralSquaredReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule008CosIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule008CosIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule008CosIntegralSquaredReduction.heads rubi08_04Rule008CosIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule008CosIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction.conditions rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction.body
      rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction.result rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, hm, hd, -, hb⟩ := hcs
  replace hm := h1 m hm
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

theorem rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction.heads rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.sinIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ => add_one_ne_zero_of_pos_real)⟩

theorem rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction.heads rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.sinIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ => add_one_ne_zero_of_pos_complex)⟩

theorem rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction.conditions rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction.body
      rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction.result rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, hm, hd, -, hb⟩ := hcs
  replace hm := h1 m hm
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

theorem rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction.heads rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h) (fun _ => add_one_ne_zero_of_pos_real)⟩

theorem rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction.heads rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => add_one_ne_zero_of_pos_complex)⟩

theorem rubi08_04Rule016CosTimesCosIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule016CosTimesCosIntegralReduction.conditions rubi08_04Rule016CosTimesCosIntegralReduction.body
      rubi08_04Rule016CosTimesCosIntegralReduction.result rubi08_04Rule016CosTimesCosIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule016CosTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_comp_affine_of_forall hs a b t).const_mul (1 * b⁻¹)).fun_mul hG).fun_add (hΦ.const_mul (-d * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule016CosTimesCosIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule016CosTimesCosIntegralReduction.heads rubi08_04Rule016CosTimesCosIntegralReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule016CosTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule016CosTimesCosIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule016CosTimesCosIntegralReduction.heads rubi08_04Rule016CosTimesCosIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule016CosTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_04Rule022SinTimesCosIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule022SinTimesCosIntegralReduction.conditions rubi08_04Rule022SinTimesCosIntegralReduction.body
      rubi08_04Rule022SinTimesCosIntegralReduction.result rubi08_04Rule022SinTimesCosIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule022SinTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_comp_affine_of_forall hc a b t).const_mul (-1 * b⁻¹)).fun_mul hG).fun_add (hΦ.const_mul (d * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule022SinTimesCosIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule022SinTimesCosIntegralReduction.heads rubi08_04Rule022SinTimesCosIntegralReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule022SinTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule022SinTimesCosIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule022SinTimesCosIntegralReduction.heads rubi08_04Rule022SinTimesCosIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule022SinTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction.conditions rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction.body
      rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction.result rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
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
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction.heads rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction.heads rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction.conditions rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction.body
      rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction.result rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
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
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction.heads rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h)⟩

theorem rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction.heads rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction.conditions rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction.body
      rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction.result rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hm : m + 1 ≠ 0 := h1 m (by tauto)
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
  have hb : b ≠ 0 := by tauto
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction.heads rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h) (fun _ => add_one_ne_zero_of_lt_neg_one_real)⟩

theorem rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction.heads rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => add_one_ne_zero_of_lt_neg_one_complex)⟩

theorem rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (hs : ∀ z, HasDerivAt I.sin (I.cos z) z)
    (hc : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction.conditions rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction.body
      rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction.result rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hm : m + 1 ≠ 0 := h1 m (by tauto)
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
  have hb : b ≠ 0 := by tauto
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction.heads rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ h => ne_of_gt h) (fun _ => add_one_ne_zero_of_lt_neg_one_real)⟩

theorem rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction.heads rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => add_one_ne_zero_of_lt_neg_one_complex)⟩

end

end OSR.Rubi
