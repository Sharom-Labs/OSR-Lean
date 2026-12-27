module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegralFunctionsAffine

@[expose] public section
noncomputable section

/-! # Exponential-integral reductions without order tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The written reduction with only the divisors it uses. -/
def rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction with
  id := "integration.rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction.heads

theorem rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.conditions rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.body
      rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.result rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions, rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.heads rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)⟩

theorem rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.heads rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)⟩

/-- The written reduction with only the divisors it uses. -/
def rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction with
  id := "integration.rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.var "b") (.int 0)] }

noncomputable def rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction.heads

theorem rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.conditions rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.body
      rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.result rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions, rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs.1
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

theorem rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.heads rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)⟩

theorem rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions.heads rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule016XPowerTimesExpIntegralEiSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)⟩

/-- The written reduction with only the divisors it uses. -/
def rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions : CalculusRule := { rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction with
  id := "integration.rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction.heads

theorem rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (ha : ∀ u v, I.exp (u + v) = I.exp u * I.exp v) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.conditions rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.body
      rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.result rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions, rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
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

theorem rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.heads rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp Real.exp_add⟩

theorem rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.heads rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule019XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp Complex.exp_add⟩

/-- The written reduction with only the divisors it uses. -/
def rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions : CalculusRule := { rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction with
  id := "integration.rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction.heads

theorem rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (ha : ∀ u v, I.exp (u + v) = I.exp u * I.exp v) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.conditions rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.body
      rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.result rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions, rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hm : m + 1 ≠ 0 := hcs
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
  field_simp
  ring

theorem rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.heads rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ h => h) Real.hasDerivAt_exp Real.exp_add⟩

theorem rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions.heads rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule020XPowerTimesExpTimesExpIntegralEiReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp Complex.exp_add⟩

end OSR.Rubi
