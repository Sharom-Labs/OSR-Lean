module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules004To044AndUnreleasedRules041To043
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: a rearranged integral, and two rules over ℝ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.5 #15: the factors in another order. -/
theorem rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting.conditions rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting.body rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting.result rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, -eventually_and] at hF ⊢
  exact ⟨hF.mono fun v w => by tauto, fun Φ hΦ => hΦ.congr_deriv (by ring)⟩

/-- RUBI 3.5 #15, over ℝ. -/
theorem rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting_holds_real : rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting.HoldsForAllExponents .real := rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting_holds_of_laws

/-- RUBI 3.5 #15, over ℂ. -/
theorem rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting_holds_complex : rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting_holds_of_laws

/-- RUBI 3.5 #26, with `ln |·|` over ℝ. -/
theorem rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm_holds_real : rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm.heads, Heads.derivative, Heads.differentiable], fun E hE env hc t hF => by
    have rd := derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm.heads]) hE
    have dd := differentiableHeadHasItsMeaning_real (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm.heads]) hE
    have K := PowerDerivativeLaws.realWithHeads E
    have lc := LogDerivativeLaws.real_with_heads E
    simp [rubi03_05Rule033LogOfFunctionOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodies, eval, evalArguments, Defined,
      DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, assignmentWithIntegralValues, dd _, K.pow_neg_one] at hc hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    obtain ⟨⟨eu, du⟩, hb⟩ := hc
    obtain ⟨⟨hu, lu⟩, h0⟩ := hF
    have la := h0.mono fun v h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
    have hd := (eventually_eventually_nhds.2 hu).mono fun v h => (rd.derivative_head_defined_and_eq_at h (du v h)).1.2
    have u0 := lu.mono fun _ h => lc.ln_ne _ h
    refine ⟨⟨⟨⟨.of_forall fun _ => trivial, la⟩, eu, hd⟩, hu, u0.mono fun _ h => .inl h⟩, fun Φ hΦ =>
      ⟨⟨⟨⟨.of_forall fun _ => trivial, la⟩, hu, lu⟩, .inl hb⟩, ?_⟩⟩
    have H2 := hasDerivAt_fun_comp (f := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v]) (lc.ln _ lu.self_of_nhds)
      (rd.derivative_head_defined_and_eq_at hu (du t hu)).2
    have H3 := hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Real.hasDerivAt_log la.self_of_nhds)
      (((hasDerivAt_id' t).const_mul (env "b")).const_add _)
    refine (((H3.fun_mul H2).mul_const (env "b")⁻¹).fun_add ((hΦ.const_mul (env "b")⁻¹).fun_neg)).congr_deriv ?_
    have h1 := mul_inv_cancel₀ hb
    linear_combination (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t]) * (env "a" + env "b" * t)⁻¹ * h1⟩

/-- RUBI 3.5 #31, over ℝ, where `v` is positive. -/
theorem rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument_holds_real : rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument.HoldsForAllExponentsWithHeads rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument.heads, Heads.gamma, Heads.logGamma, Heads.differByPositiveReal], fun E hE env hc t hF => by
    have h1 := hE Heads.gamma (by simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument.heads]) _ rfl
    have h2 := hE Heads.logGamma (by simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument.heads]) _ rfl
    have h3 := hE Heads.differByPositiveReal (by simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument.heads]) _ rfl
    have g1 : ∀ z, E.head ⟨"hypergeo0", "gamma"⟩ [z] = Real.Gamma z := fun z => (h1 [z]).1
    have g2 : ∀ z, E.headDefined ⟨"hypergeo0", "gamma"⟩ [z] ↔ ∀ n : ℕ, z ≠ -n := fun z => (h1 [z]).2
    have g3 : ∀ z, E.head ⟨"rubi1", "LogGamma"⟩ [z] = Heads.realLogGamma z := fun z => (h2 [z]).1
    have g4 : ∀ z, E.headDefined ⟨"rubi1", "LogGamma"⟩ [z] ↔ 0 < z := fun z => (h2 [z]).2
    simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionPositiveArgument, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, FieldInterpretation.withHeadInterpretation, g1, g2, g3, g4,
      -eventually_and] at hF ⊢
    have hp := hc _ (List.mem_cons_self)
    simp only [ConditionHoldsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodies, FieldInterpretation.withHeadInterpretation] at hp
    have hp := (h3 _ _).1 hp.2.2
    simp [Heads.differByPositiveRealMeaning, evalWithPowers, evalArgumentsWithPowers,
      DefinedWithPowers, DefinedArgumentsWithPowers] at hp
    have hv := hF.mono fun v w => hp v w.2.1.1
    have e : ∀ v, 0 < E.fn "v" [v] → FieldInterpretation.real.ln (Real.Gamma (E.fn "v" [v])) = Heads.realLogGamma (E.fn "v" [v]) :=
      fun v h => (Heads.realLogGamma_eq_log_gamma h).symm
    refine ⟨⟨hF.mono fun v w => w.1, (hF.and hv).mono fun v w => ⟨w.1.1, w.1.2.1.1, w.2⟩⟩, fun Φ _ H2 =>
      ⟨(hF.and hv).mono fun v w => ⟨w.1.2, w.1.2.1.1, w.2⟩, ?_⟩⟩
    rw [e t hv.self_of_nhds]
    exact H2.congr_of_eventuallyEq (hv.mono fun v h => by beta_reduce; rw [e v h]; ring)⟩

end OSR.Rubi
