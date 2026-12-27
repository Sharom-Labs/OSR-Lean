module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.LogIntegral
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegralFunctionsAffine

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

Integrations by parts with `ExpIntegralEi` or `LogIntegral` at `a + b x`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi08_03Rule010ExpIntegralEiClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_03Rule010ExpIntegralEiClosedForm.conditions rubi08_03Rule010ExpIntegralEiClosedForm.body rubi08_03Rule010ExpIntegralEiClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_03Rule010ExpIntegralEiClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hF.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (((hasDerivAt_const_add_const_mul_id a b t).fun_mul hG).mul_const b⁻¹).fun_add
    ((hasDerivAt_comp_affine_of_forall he a b t).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  field_simp
  ring

theorem rubi08_03Rule010ExpIntegralEiClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule010ExpIntegralEiClosedForm.heads rubi08_03Rule010ExpIntegralEiClosedForm .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule010ExpIntegralEiClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp⟩

theorem rubi08_03Rule010ExpIntegralEiClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule010ExpIntegralEiClosedForm.heads rubi08_03Rule010ExpIntegralEiClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule010ExpIntegralEiClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp⟩

theorem rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction.conditions rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction.body
      rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction.result rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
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

theorem rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction.heads rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp⟩

theorem rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction.heads rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule013LinearPowerTimesExpIntegralEiReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp⟩

theorem rubi08_03Rule014ExpIntegralEiSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule014ExpIntegralEiSquaredReduction.conditions rubi08_03Rule014ExpIntegralEiSquaredReduction.body
      rubi08_03Rule014ExpIntegralEiSquaredReduction.result rubi08_03Rule014ExpIntegralEiSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule014ExpIntegralEiSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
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

theorem rubi08_03Rule014ExpIntegralEiSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule014ExpIntegralEiSquaredReduction.heads rubi08_03Rule014ExpIntegralEiSquaredReduction .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule014ExpIntegralEiSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp⟩

theorem rubi08_03Rule014ExpIntegralEiSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule014ExpIntegralEiSquaredReduction.heads rubi08_03Rule014ExpIntegralEiSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule014ExpIntegralEiSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp⟩

theorem rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction.conditions rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction.body
      rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction.result rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  have hm := h1 m (by tauto)
  have hD : ∀ᶠ v in 𝓝 t, a + b * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined v m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m (-1) hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  have hp2 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  obtain ⟨e, hP⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt (a := 0) (b := 1) (t := t) K (by simpa using hp.self_of_nhds)
  simp only [zero_add, one_mul, mul_one] at e hP
  obtain ⟨e1, hQ⟩ := linear_pow_succ_eq_and_hasDerivAt (a := 0) (b := 1) (t := t) K (by simpa using hp.self_of_nhds)
  simp only [zero_add, one_mul, mul_one] at e1 hQ
  obtain ⟨G', hG, hf⟩ := ic.exists_hasDerivAt_affine_mul_eq (b := b) hD.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hQ.fun_mul (hG.fun_pow 2)).mul_const (m + 1)⁻¹).fun_add
    (((hP.const_mul a).fun_mul (hG.fun_pow 2)).mul_const ((m + 1)⁻¹ * b⁻¹))).fun_add
    (hΦ1.const_mul (-2 * (m + 1)⁻¹))).fun_add (hΦ2.const_mul (-a * m * ((m + 1)⁻¹ * b⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1, e, ← hf]
  have hb : b ≠ 0 := by tauto
  push_cast
  field_simp
  ring

theorem rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction.heads rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp
    (fun _ => add_one_ne_zero_of_pos_real)⟩

theorem rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction.heads rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp
    (fun _ => add_one_ne_zero_of_pos_complex)⟩

theorem rubi08_03Rule018ExpTimesExpIntegralEiReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (ha : ∀ u v, I.exp (u + v) = I.exp u * I.exp v) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule018ExpTimesExpIntegralEiReduction.conditions rubi08_03Rule018ExpTimesExpIntegralEiReduction.body
      rubi08_03Rule018ExpTimesExpIntegralEiReduction.result rubi08_03Rule018ExpTimesExpIntegralEiReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule018ExpTimesExpIntegralEiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hx : I.exp (a + c + (b + d) * t) = I.exp (a + b * t) * I.exp (c + d * t) := by
    rw [← ha]; ring_nf
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_comp_affine_of_forall he a b t).fun_mul hG).mul_const b⁻¹).fun_add (hΦ.const_mul (-d * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [hx]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_03Rule018ExpTimesExpIntegralEiReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule018ExpTimesExpIntegralEiReduction.heads rubi08_03Rule018ExpTimesExpIntegralEiReduction .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule018ExpTimesExpIntegralEiReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp Real.exp_add⟩

theorem rubi08_03Rule018ExpTimesExpIntegralEiReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule018ExpTimesExpIntegralEiReduction.heads rubi08_03Rule018ExpTimesExpIntegralEiReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule018ExpTimesExpIntegralEiReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp Complex.exp_add⟩

theorem rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (ha : ∀ u v, I.exp (u + v) = I.exp u * I.exp v) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction.conditions rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction.body
      rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction.result rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined v m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m (-1) hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hx : I.exp (a + c + (b + d) * t) = I.exp (a + b * t) * I.exp (c + d * t) := by
    rw [← ha]; ring_nf
  obtain ⟨e, hP⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt (a := 0) (b := 1) (t := t) K (by simpa using hp.self_of_nhds)
  simp only [zero_add, one_mul, mul_one] at e hP
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hP.fun_mul (hasDerivAt_comp_affine_of_forall he a b t)).fun_mul hG).mul_const b⁻¹).fun_add
    (hΦ1.const_mul (-d * b⁻¹))).fun_add (hΦ2.const_mul (-m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [hx, e]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction.heads rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp Real.exp_add⟩

theorem rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction.heads rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp Complex.exp_add⟩

theorem rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (ha : ∀ u v, I.exp (u + v) = I.exp u * I.exp v)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction.conditions rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction.body
      rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction.result rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hm := h1 m (by tauto)
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined v m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hx : I.exp (a + c + (b + d) * t) = I.exp (a + b * t) * I.exp (c + d * t) := by
    rw [← ha]; ring_nf
  obtain ⟨e, hP⟩ := linear_pow_succ_eq_and_hasDerivAt (a := 0) (b := 1) (t := t) K (by simpa using hp.self_of_nhds)
  simp only [zero_add, one_mul, mul_one] at e hP
  have hG := ic.hasDerivAt_affine_of_ne_zero hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hP.fun_mul (hasDerivAt_comp_affine_of_forall he a b t)).fun_mul hG).mul_const (m + 1)⁻¹).fun_add
    (hΦ1.const_mul (-d * (m + 1)⁻¹))).fun_add (hΦ2.const_mul (-b * (m + 1)⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [hx, e]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction.heads rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp Real.exp_add
    (fun _ => add_one_ne_zero_of_lt_neg_one_real)⟩

theorem rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction.heads rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp Complex.exp_add
    (fun _ => add_one_ne_zero_of_lt_neg_one_complex)⟩

theorem rubi08_03Rule027LinearPowerTimesLogIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : LogarithmIntegralDerivativeLaws I G D) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule027LinearPowerTimesLogIntegralReduction.conditions rubi08_03Rule027LinearPowerTimesLogIntegralReduction.body
      rubi08_03Rule027LinearPowerTimesLogIntegralReduction.result rubi08_03Rule027LinearPowerTimesLogIntegralReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule027LinearPowerTimesLogIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hm, hd, -, hb⟩ := hcs
  have hm : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hl : ∀ᶠ v in 𝓝 t, I.lnDefined (a + b * v) := hD.mono fun v hv => (lc.ln _ hv).1
  have hi : ∀ᶠ v in 𝓝 t, ¬I.ln (a + b * v) = 0 ∨ P.powDefined (I.ln (a + b * v)) (-1) :=
    hD.mono fun v hv => Or.inl (lc.ln _ hv).2.1
  obtain ⟨e, hP⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  have h0 := (lc.ln _ hD.self_of_nhds).2.1
  have hG : HasDerivAt (fun v => G (a + b * v)) ((I.ln (a + b * t))⁻¹ * b) t :=
    (lc.deriv _ hD.self_of_nhds).comp t (hasDerivAt_const_add_const_mul_id a b t)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((hP.fun_mul hG).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add (hΦ.const_mul (-b * ((m + 1)⁻¹ * d⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e]
  field_simp
  ring

theorem rubi08_03Rule027LinearPowerTimesLogIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule027LinearPowerTimesLogIntegralReduction.heads rubi08_03Rule027LinearPowerTimesLogIntegralReduction .real :=
  ⟨logIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule027LinearPowerTimesLogIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogarithmIntegralDerivativeLaws.real hE)⟩

theorem rubi08_03Rule027LinearPowerTimesLogIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule027LinearPowerTimesLogIntegralReduction.heads rubi08_03Rule027LinearPowerTimesLogIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨logIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule027LinearPowerTimesLogIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (LogarithmIntegralDerivativeLaws.complex hE)⟩

end

end OSR.Rubi
