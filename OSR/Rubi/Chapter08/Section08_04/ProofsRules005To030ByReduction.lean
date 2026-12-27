module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_04.StatedRules001To031
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPoints
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.4: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
integral function (`IntegralFunctionDerivativeLaws`, in `OSR.Toolkit.IntegralFunctions`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction.conditions rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction.body
      rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction.result rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction.heads rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.sinIntegral_derivativeLaws_real hE)
    (fun _ => add_one_ne_zero_of_pos_real)⟩

theorem rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction.heads rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.sinIntegral_derivativeLaws_complex hE)
    (fun _ => add_one_ne_zero_of_pos_complex)⟩

theorem rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction.conditions rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction.body
      rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction.result rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction.heads rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    (fun _ => add_one_ne_zero_of_pos_real)⟩

theorem rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction.heads rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_04.cosIntegral_derivativeLaws_complex hE)
    (fun _ => add_one_ne_zero_of_pos_complex)⟩

theorem rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (Lc : LogDerivativeLaws I) (h0 : ∀ u ∈ D, u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction.conditions rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction.body
      rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction.result rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨hp, hl⟩, hD⟩ := hF
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, (¬d = 0 ∧ ¬a + b * I.ln (c * P.pow v n) = 0) ∨
      P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (-1) := hD.mono fun v hv => by
    exact Or.inr (K.defined_neg_one (h0 _ hv))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.hasDerivAt_comp_linear_ln_monomial K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds hu
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add (hΦ.const_mul (b * d * n)).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hd := left_ne_zero_of_mul hu
  have hr := right_ne_zero_of_mul hu
  field_simp
  ring_nf

theorem rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction.heads rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction .real :=
  ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_04.cosIntegral_derivativeLaws_real hE)
    (LogDerivativeLaws.real_with_heads E) (fun _ h => ne_of_gt h)⟩

/-! Rules that leave out the zeros of the argument. -/

/-- By parts, with `(c + d x)^(m+1) / (d (m+1))` as the integral of `(c + d x)^m`. -/
theorem rubi08_04Rule005LinearPowerTimesSinIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule005LinearPowerTimesSinIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_04Rule005LinearPowerTimesSinIntegralReduction])
    simpa [rubi08_04Rule005LinearPowerTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule005LinearPowerTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hm, hd, -, hb⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬a + b * v = 0 ∨ P.powDefined (a + b * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine (((hp2.fun_mul hG).mul_const (((m + 1)⁻¹ * d⁻¹))).fun_add
    (hΦ.const_mul (-(b * ((m + 1)⁻¹ * d⁻¹))))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_04Rule005LinearPowerTimesSinIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule005LinearPowerTimesSinIntegralReduction.heads rubi08_04Rule005LinearPowerTimesSinIntegralReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule005LinearPowerTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule005LinearPowerTimesSinIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule005LinearPowerTimesSinIntegralReduction.heads rubi08_04Rule005LinearPowerTimesSinIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule005LinearPowerTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `sin (a + b x)`. -/
theorem rubi08_04Rule015SinTimesSinIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule015SinTimesSinIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_04Rule015SinTimesSinIntegralReduction])
    simpa [rubi08_04Rule015SinTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule015SinTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hD, hu⟩ := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cos (a + b * t))
  refine (((hT.fun_mul hG).mul_const (-b⁻¹)).fun_add
    (hΦ.const_mul (d * b⁻¹))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by ring)
  have hb := hcs.1
  field_simp
  ring

theorem rubi08_04Rule015SinTimesSinIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule015SinTimesSinIntegralReduction.heads rubi08_04Rule015SinTimesSinIntegralReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule015SinTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule015SinTimesSinIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule015SinTimesSinIntegralReduction.heads rubi08_04Rule015SinTimesSinIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule015SinTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `cos (a + b x)`. -/
theorem rubi08_04Rule021CosTimesSinIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule021CosTimesSinIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_04Rule021CosTimesSinIntegralReduction])
    simpa [rubi08_04Rule021CosTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule021CosTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hD, hu⟩ := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sin (a + b * t))
  refine (((hT.fun_mul hG).mul_const (b⁻¹)).fun_add
    (hΦ.const_mul (-(d * b⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by ring)
  have hb := hcs.1
  field_simp
  ring

theorem rubi08_04Rule021CosTimesSinIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule021CosTimesSinIntegralReduction.heads rubi08_04Rule021CosTimesSinIntegralReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule021CosTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule021CosTimesSinIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule021CosTimesSinIntegralReduction.heads rubi08_04Rule021CosTimesSinIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule021CosTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `sin (a + b x)`. -/
theorem rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction])
    simpa [rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, -, -, hb, -⟩ := hcs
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

theorem rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction.heads rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction.heads rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `cos (a + b x)`. -/
theorem rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction])
    simpa [rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, -, -, hb, -⟩ := hcs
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

theorem rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction.heads rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction.heads rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `(e + f x)^m`. -/
theorem rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (oc : ∀ a b, I.lt a b → a ≠ b)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction])
    simpa [rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, hm, hf, -, -⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => oc _ _ hm (eq_neg_of_add_eq_zero_left h)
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

theorem rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction.heads rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) StrictOrderLaws.real.ne
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction.heads rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) StrictOrderLaws.complex.ne
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `(e + f x)^m`. -/
theorem rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (oc : ∀ a b, I.lt a b → a ≠ b)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction])
    simpa [rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, hm, hf, -, -⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => oc _ _ hm (eq_neg_of_add_eq_zero_left h)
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

theorem rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction.heads rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) StrictOrderLaws.real.ne
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

theorem rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction.heads rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) StrictOrderLaws.complex.ne
    (Section08_04.sinIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with `x` as the integral of `1`. -/
theorem rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (Lc : LogDerivativeLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    simp [rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
    obtain ⟨hd, hb, hc, hn⟩ := hcs
    obtain ⟨⟨hp, hl⟩, -⟩ := hF
    exact ⟨⟨hp.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds⟩,
      eventually_ne_zero_log K Lc hb hn hp.self_of_nhds hl.self_of_nhds⟩
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hd, hb, hc, hn⟩ := hcs
  obtain ⟨⟨⟨hp, hl⟩, hD⟩, -, hr⟩ := hF
  have hi : ∀ᶠ v in 𝓝 t, (¬d = 0 ∧ ¬a + b * I.ln (c * P.pow v n) = 0) ∨
      P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (-1) := hr.mono fun v hv => Or.inl ⟨hd, hv⟩
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hr := hr.self_of_nhds
  have hG := ic.hasDerivAt_comp_linear_ln_monomial K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds (mul_ne_zero hd hr)
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add (hΦ.const_mul (b * d * n)).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  field_simp
  ring_nf

theorem rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction.heads rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

/-- By parts, with the integral of `(e x)^m`. -/
theorem rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (Lc : LogDerivativeLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D) :
    rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    simp [rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
    obtain ⟨hm, he, -, hd, hb, hc, hn⟩ := hcs
    obtain ⟨-, ⟨hp, hl⟩, -⟩ := hF
    exact ⟨⟨hp.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds⟩,
      eventually_ne_zero_log K Lc hb hn hp.self_of_nhds hl.self_of_nhds⟩
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨hm, he, -, hd, hb, hc, hn⟩ := hcs
  obtain ⟨⟨hq, ⟨hp, hl⟩, hD⟩, -, hr⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have hq1 : ∀ᶠ v in 𝓝 t, P.powDefined (e * v) (m + 1) := hq.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, (¬d = 0 ∧ ¬a + b * I.ln (c * P.pow v n) = 0) ∨
      P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (-1) := hr.mono fun v hv => Or.inl ⟨hd, hv⟩
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hr := hr.self_of_nhds
  have hG := ic.hasDerivAt_comp_linear_ln_monomial K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds (mul_ne_zero hd hr)
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have hq2 := (K.deriv _ _ hq1.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul e)
  have h3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) := by
    simpa using K.pow_add_int _ m 1 (mul_ne_zero he hx)
  rw [add_sub_cancel_right] at hq2
  have H := ((hq2.fun_mul hG).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    (hΦ.const_mul (b * d * n * (m + 1)⁻¹)).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp])
  simp only [Function.comp, h3]
  field_simp
  ring_nf

theorem rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction.heads rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction.heads rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) Section08_04.cosIntegral_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction]) (by simp [rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := Section08_04.cosIntegral_derivativeLaws_complex hE
      rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow ⟨H.head, H.dom, H.deriv⟩ (LogDerivativeLaws.complex_away_from_log_cut E) (fun _ h => Complex.slitPlane_ne_zero h)

/-- `rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction` over ℂ, off the branch cut and the excluded points. -/
theorem rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction.heads rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) Section08_04.sinIntegral_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction]) (by simp [rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := Section08_04.sinIntegral_derivativeLaws_complex hE
      rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction` over ℂ, off the branch cut and the excluded points. -/
theorem rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction.heads rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) Section08_04.sinIntegral_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction]) (by simp [rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := Section08_04.sinIntegral_derivativeLaws_complex hE
      rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) ⟨H.head, H.dom, H.deriv⟩

end

end OSR.Rubi
