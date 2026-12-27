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
def rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction with
  id := "integration.rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction.heads

theorem rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (_hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.conditions rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.body
      rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.result rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions, rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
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
  field_simp
  ring

theorem rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.heads rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.heads rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction with
  id := "integration.rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction.heads

theorem rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (_hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.conditions rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.body
      rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.result rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions, rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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
    (hΦ2.const_mul (-b * ((m + 1)⁻¹ * f⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.heads rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions.heads rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction with
  id := "integration.rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction.heads

theorem rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (_hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.conditions rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.body
      rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.result rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions, rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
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
  field_simp
  ring

theorem rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.heads rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.heads rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

/-- The printed by-parts formula, without rule-selection tests. -/
def rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions : CalculusRule := { rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction with
  id := "integration.rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction.heads

theorem rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (_hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.conditions rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.body
      rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.result rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions, rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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

theorem rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.heads rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions.heads rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

end OSR.Rubi
