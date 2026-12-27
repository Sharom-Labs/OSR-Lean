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

/-! # Hyperbolic integral reductions: only the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction with
  id := "integration.rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction.heads

theorem rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) (fd : ∀ u, I.fnDefined .sinh u) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.conditions rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.body
      rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.result rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions, rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fd] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.heads rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_real hE) (fun _ => trivial)⟩

theorem rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.heads rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule009XPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_complex hE) (fun _ => trivial)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction with
  id := "integration.rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction.heads

theorem rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D) (fd : ∀ u, I.fnDefined .cosh u) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.conditions rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.body
      rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.result rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions, rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fd] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.heads rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE) (fun _ => trivial)⟩

theorem rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.heads rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule010XPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE) (fun _ => trivial)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction with
  id := "integration.rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction.heads

theorem rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (_hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (_hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.conditions rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.body
      rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.result rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions, rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs] at hcs hF ⊢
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

theorem rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.heads rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial)⟩

theorem rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions.heads rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction with
  id := "integration.rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction.heads

theorem rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (_hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (_hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fc : ∀ u, I.fnDefined .cosh u)
    (_h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.conditions rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.body
      rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.result rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions, rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fc] at hcs hF ⊢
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

theorem rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.heads rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions.heads rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

end OSR.Rubi
