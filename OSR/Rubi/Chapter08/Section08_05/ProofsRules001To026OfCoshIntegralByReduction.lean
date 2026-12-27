module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_05.StatedRules001To031
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegralFunctionsAffine

@[expose] public section
noncomputable section

/-! # Rubi section 8.5: proofs (core v2 layout, docs/core-v2.md)

Integrations by parts with `SinhIntegral` or `CoshIntegral` at `a + b x`.  In the rules with `CoshIntegral`
the argument is nonzero wherever the integrand is defined, so the remaining integrand, which
divides by it, is defined there too. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi08_05Rule001SinhIntegralClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_05Rule001SinhIntegralClosedForm.conditions rubi08_05Rule001SinhIntegralClosedForm.body rubi08_05Rule001SinhIntegralClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_05Rule001SinhIntegralClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul hG).mul_const b⁻¹).fun_add
    (((hasDerivAt_comp_affine_of_forall hc a b t)).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  field_simp
  ring

theorem rubi08_05Rule001SinhIntegralClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule001SinhIntegralClosedForm.heads rubi08_05Rule001SinhIntegralClosedForm .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule001SinhIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial)⟩

theorem rubi08_05Rule001SinhIntegralClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule001SinhIntegralClosedForm.heads rubi08_05Rule001SinhIntegralClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule001SinhIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial)⟩

theorem rubi08_05Rule002CoshIntegralClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_05Rule002CoshIntegralClosedForm.conditions rubi08_05Rule002CoshIntegralClosedForm.body rubi08_05Rule002CoshIntegralClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_05Rule002CoshIntegralClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul hG).mul_const b⁻¹).fun_add
    (((hasDerivAt_comp_affine_of_forall hs a b t)).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  field_simp
  ring

theorem rubi08_05Rule002CoshIntegralClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule002CoshIntegralClosedForm.heads rubi08_05Rule002CoshIntegralClosedForm .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule002CoshIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule002CoshIntegralClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule002CoshIntegralClosedForm.heads rubi08_05Rule002CoshIntegralClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule002CoshIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_05Rule006LinearPowerTimesCoshIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule006LinearPowerTimesCoshIntegralReduction.conditions rubi08_05Rule006LinearPowerTimesCoshIntegralReduction.body
      rubi08_05Rule006LinearPowerTimesCoshIntegralReduction.result rubi08_05Rule006LinearPowerTimesCoshIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule006LinearPowerTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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

theorem rubi08_05Rule006LinearPowerTimesCoshIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule006LinearPowerTimesCoshIntegralReduction.heads rubi08_05Rule006LinearPowerTimesCoshIntegralReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule006LinearPowerTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule006LinearPowerTimesCoshIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule006LinearPowerTimesCoshIntegralReduction.heads rubi08_05Rule006LinearPowerTimesCoshIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule006LinearPowerTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_05Rule007SinhIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule007SinhIntegralSquaredReduction.conditions rubi08_05Rule007SinhIntegralSquaredReduction.body
      rubi08_05Rule007SinhIntegralSquaredReduction.result rubi08_05Rule007SinhIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule007SinhIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul (hG.fun_pow 2)).mul_const b⁻¹).fun_add (hΦ.const_mul (-2))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  push_cast
  field_simp
  ring

theorem rubi08_05Rule007SinhIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule007SinhIntegralSquaredReduction.heads rubi08_05Rule007SinhIntegralSquaredReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule007SinhIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial)⟩

theorem rubi08_05Rule007SinhIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule007SinhIntegralSquaredReduction.heads rubi08_05Rule007SinhIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule007SinhIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial)⟩

theorem rubi08_05Rule008CoshIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule008CoshIntegralSquaredReduction.conditions rubi08_05Rule008CoshIntegralSquaredReduction.body
      rubi08_05Rule008CoshIntegralSquaredReduction.result rubi08_05Rule008CoshIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule008CoshIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul (hG.fun_pow 2)).mul_const b⁻¹).fun_add (hΦ.const_mul (-2))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  push_cast
  field_simp
  ring

theorem rubi08_05Rule008CoshIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule008CoshIntegralSquaredReduction.heads rubi08_05Rule008CoshIntegralSquaredReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule008CoshIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule008CoshIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule008CoshIntegralSquaredReduction.heads rubi08_05Rule008CoshIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule008CoshIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction.conditions rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction.body
      rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction.result rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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

theorem rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction.heads rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ => add_one_ne_zero_of_pos_real)⟩

theorem rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction.heads rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ => add_one_ne_zero_of_pos_complex)⟩

theorem rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction.conditions rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction.body
      rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction.result rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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

theorem rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction.heads rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h) (fun _ => add_one_ne_zero_of_pos_real)⟩

theorem rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction.heads rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => add_one_ne_zero_of_pos_complex)⟩

theorem rubi08_05Rule016CoshTimesCoshIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule016CoshTimesCoshIntegralReduction.conditions rubi08_05Rule016CoshTimesCoshIntegralReduction.body
      rubi08_05Rule016CoshTimesCoshIntegralReduction.result rubi08_05Rule016CoshTimesCoshIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule016CoshTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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

theorem rubi08_05Rule016CoshTimesCoshIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule016CoshTimesCoshIntegralReduction.heads rubi08_05Rule016CoshTimesCoshIntegralReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule016CoshTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule016CoshTimesCoshIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule016CoshTimesCoshIntegralReduction.heads rubi08_05Rule016CoshTimesCoshIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule016CoshTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_05Rule022SinhTimesCoshIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule022SinhTimesCoshIntegralReduction.conditions rubi08_05Rule022SinhTimesCoshIntegralReduction.body
      rubi08_05Rule022SinhTimesCoshIntegralReduction.result rubi08_05Rule022SinhTimesCoshIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule022SinhTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_comp_affine_of_forall hc a b t).const_mul (1 * b⁻¹)).fun_mul hG).fun_add (hΦ.const_mul (-d * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_05Rule022SinhTimesCoshIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule022SinhTimesCoshIntegralReduction.heads rubi08_05Rule022SinhTimesCoshIntegralReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule022SinhTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule022SinhTimesCoshIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule022SinhTimesCoshIntegralReduction.heads rubi08_05Rule022SinhTimesCoshIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule022SinhTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction.conditions rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction.body
      rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction.result rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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

theorem rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction.heads rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction.heads rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction.conditions rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction.body
      rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction.result rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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
  have H := (((hP.fun_mul ((hasDerivAt_comp_affine_of_forall hc a b t).const_mul (1 * b⁻¹))).fun_mul
    hG).fun_add (hΦ1.const_mul (-d * b⁻¹))).fun_add (hΦ2.const_mul (-f * m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hb : b ≠ 0 := by tauto
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction.heads rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction.heads rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction.conditions rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction.body
      rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction.result rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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
    (hΦ2.const_mul (-b * ((m + 1)⁻¹ * f⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hb : b ≠ 0 := by tauto
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction.heads rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h) (fun _ => add_one_ne_zero_of_lt_neg_one_real)⟩

theorem rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction.heads rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => add_one_ne_zero_of_lt_neg_one_complex)⟩

theorem rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction.conditions rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction.body
      rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction.result rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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

theorem rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction.heads rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h) (fun _ => add_one_ne_zero_of_lt_neg_one_real)⟩

theorem rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction.heads rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => add_one_ne_zero_of_lt_neg_one_complex)⟩

end

end OSR.Rubi
