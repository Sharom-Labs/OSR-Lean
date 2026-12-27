module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_05.StatedRules001To031
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPoints
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.5: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
integral function (`IntegralFunctionDerivativeLaws`, in `OSR.Toolkit.IntegralFunctions`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) (fd : ∀ u, I.fnDefined .sinh u) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction.conditions rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction.body
      rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction.result rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fd] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction.heads rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_real hE)
    (fun _ => add_one_ne_zero_of_pos_real) (fun _ => trivial)⟩

theorem rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction.heads rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.sinhIntegral_derivativeLaws_complex hE)
    (fun _ => add_one_ne_zero_of_pos_complex) (fun _ => trivial)⟩

theorem rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) (fd : ∀ u, I.fnDefined .cosh u) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction.conditions rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction.body
      rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction.result rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fd] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction.heads rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    (fun _ => add_one_ne_zero_of_pos_real) (fun _ => trivial)⟩

theorem rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction.heads rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_05.coshIntegral_derivativeLaws_complex hE)
    (fun _ => add_one_ne_zero_of_pos_complex) (fun _ => trivial)⟩

theorem rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (Lc : LogDerivativeLaws I) (h0 : ∀ u ∈ D, u ≠ 0) (fd : ∀ u, I.fnDefined .cosh u) :
    ReductionHoldsForAllExponents I P "x" rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction.conditions rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction.body
      rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction.result rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_neg_one, fd] at hcs hF ⊢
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

theorem rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction.heads rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction .real :=
  ⟨Section08_05.coshIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_05.coshIntegral_derivativeLaws_real hE)
    (LogDerivativeLaws.real_with_heads E) (fun _ h => ne_of_gt h) (fun _ => trivial)⟩

/-! Rules that leave out the zeros of the argument. -/

/-- By parts, with `(c + d x)^(m+1) / (d (m+1))` as the integral of `(c + d x)^m`. -/
theorem rubi08_05Rule005LinearPowerTimesSinhIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule005LinearPowerTimesSinhIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_05Rule005LinearPowerTimesSinhIntegralReduction])
    simpa [rubi08_05Rule005LinearPowerTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule005LinearPowerTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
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

theorem rubi08_05Rule005LinearPowerTimesSinhIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule005LinearPowerTimesSinhIntegralReduction.heads rubi08_05Rule005LinearPowerTimesSinhIntegralReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule005LinearPowerTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule005LinearPowerTimesSinhIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule005LinearPowerTimesSinhIntegralReduction.heads rubi08_05Rule005LinearPowerTimesSinhIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule005LinearPowerTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `sinh (a + b x)`. -/
theorem rubi08_05Rule015SinhTimesSinhIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule015SinhTimesSinhIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_05Rule015SinhTimesSinhIntegralReduction])
    simpa [rubi08_05Rule015SinhTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule015SinhTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hD, hu⟩ := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cosh (a + b * t))
  refine (((hT.fun_mul hG).mul_const (b⁻¹)).fun_add
    (hΦ.const_mul (-(d * b⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by ring)
  have hb := hcs.1
  field_simp
  ring

theorem rubi08_05Rule015SinhTimesSinhIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule015SinhTimesSinhIntegralReduction.heads rubi08_05Rule015SinhTimesSinhIntegralReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule015SinhTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule015SinhTimesSinhIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule015SinhTimesSinhIntegralReduction.heads rubi08_05Rule015SinhTimesSinhIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule015SinhTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `cosh (a + b x)`. -/
theorem rubi08_05Rule021CoshTimesSinhIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule021CoshTimesSinhIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_05Rule021CoshTimesSinhIntegralReduction])
    simpa [rubi08_05Rule021CoshTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule021CoshTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hD, hu⟩ := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := ic.hasDerivAt_comp_const_add_mul hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sinh (a + b * t))
  refine (((hT.fun_mul hG).mul_const (b⁻¹)).fun_add
    (hΦ.const_mul (-(d * b⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by ring)
  have hb := hcs.1
  field_simp
  ring

theorem rubi08_05Rule021CoshTimesSinhIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule021CoshTimesSinhIntegralReduction.heads rubi08_05Rule021CoshTimesSinhIntegralReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule021CoshTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule021CoshTimesSinhIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule021CoshTimesSinhIntegralReduction.heads rubi08_05Rule021CoshTimesSinhIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule021CoshTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `sinh (a + b x)`. -/
theorem rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction])
    simpa [rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, -, -, hb, -⟩ := hcs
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

theorem rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction.heads rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction.heads rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `cosh (a + b x)`. -/
theorem rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction])
    simpa [rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, -, -, hb, -⟩ := hcs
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

theorem rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction.heads rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction.heads rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `(e + f x)^m`. -/
theorem rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (oc : ∀ a b, I.lt a b → a ≠ b)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction])
    simpa [rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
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
  have hT := hasDerivAt_linear_comp (A.sinh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const ((m + 1)⁻¹ * f⁻¹)).fun_add
    (h1.const_mul (-(d * ((m + 1)⁻¹ * f⁻¹))))).fun_add
      (h2.const_mul (-(b * ((m + 1)⁻¹ * f⁻¹)))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction.heads rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) StrictOrderLaws.real.ne
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction.heads rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) StrictOrderLaws.complex.ne
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with the integral of `(e + f x)^m`. -/
theorem rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I)
    (oc : ∀ a b, I.lt a b → a ≠ b)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction])
    simpa [rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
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
  have hT := hasDerivAt_linear_comp (A.cosh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const ((m + 1)⁻¹ * f⁻¹)).fun_add
    (h1.const_mul (-(d * ((m + 1)⁻¹ * f⁻¹))))).fun_add
      (h2.const_mul (-(b * ((m + 1)⁻¹ * f⁻¹)))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction.heads rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) StrictOrderLaws.real.ne
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

theorem rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction.heads rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) StrictOrderLaws.complex.ne
    (Section08_05.sinhIntegral_derivativeLaws_complex hE)⟩

/-- By parts, with `x` as the integral of `1`. -/
theorem rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (Lc : LogDerivativeLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    simp [rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
    obtain ⟨hd, hb, hc, hn⟩ := hcs
    obtain ⟨⟨hp, hl⟩, -⟩ := hF
    exact ⟨⟨hp.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds⟩,
      eventually_ne_zero_log K Lc hb hn hp.self_of_nhds hl.self_of_nhds⟩
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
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

theorem rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction.heads rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

/-- By parts, with the integral of `(e x)^m`. -/
theorem rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (Lc : LogDerivativeLaws I)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    simp [rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
    obtain ⟨hm, he, -, hd, hb, hc, hn⟩ := hcs
    obtain ⟨-, ⟨hp, hl⟩, -⟩ := hF
    exact ⟨⟨hp.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds⟩,
      eventually_ne_zero_log K Lc hb hn hp.self_of_nhds hl.self_of_nhds⟩
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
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

theorem rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction.heads rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction.heads rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) Section08_05.coshIntegral_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction]) (by simp [rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := Section08_05.coshIntegral_derivativeLaws_complex hE
      rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow ⟨H.head, H.dom, H.deriv⟩ (LogDerivativeLaws.complex_away_from_log_cut E) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => trivial)

/-- `rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction` over ℂ, off the branch cut and the excluded points. -/
theorem rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction.heads rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) Section08_05.sinhIntegral_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction]) (by simp [rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := Section08_05.sinhIntegral_derivativeLaws_complex hE
      rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).fn (LogDerivativeLaws.complex_away_from_log_cut E) ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction` over ℂ, off the branch cut and the excluded points. -/
theorem rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction.heads rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) Section08_05.sinhIntegral_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction]) (by simp [rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := Section08_05.sinhIntegral_derivativeLaws_complex hE
      rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).fn (LogDerivativeLaws.complex_away_from_log_cut E) ⟨H.head, H.dom, H.deriv⟩

end

end OSR.Rubi
