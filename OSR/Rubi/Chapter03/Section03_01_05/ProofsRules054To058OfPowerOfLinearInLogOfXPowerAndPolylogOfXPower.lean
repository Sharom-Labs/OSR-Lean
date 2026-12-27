module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules046To058
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md)

Rules with `PolyLog[k, e x^q]` (`PolyLogDerivativeLaws`, in `OSR.Toolkit.PolyLog`).  Over ℂ the integrands of
#38 and #39 are also defined where `c x^n` is on the branch cut of `ln`, and there the logarithm in
the result has no derivative; so those two proofs are over ℝ only. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (lc : PolyLogDerivativeLaws I L D) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.conditions rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.body
      rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.result rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun _ hE => rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (PolyLogDerivativeLaws.real hE)⟩

theorem rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun _ hE => rubi03_01_05Rule054PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (PolyLogDerivativeLaws.complex hE)⟩

theorem rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D)
    (A : PowerAlgebraLaws I P) (G : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.conditions rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.body
      rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.result rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hq0, -⟩ := hcs
  obtain ⟨⟨⟨hq, hD⟩, ⟨hn, hl⟩, hp⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hcn := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcn
  have hxn := right_ne_zero_of_mul hcn
  have hlog : HasDerivAt (fun v => a + b * I.ln (c * P.pow v n)) (b * n / t) t := by
    refine (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_pow_div hn.self_of_nhds).const_mul c)).const_mul b).const_add a).congr_deriv ?_
    field_simp
  have hp' := hp.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow (s := k) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hL.fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n))
    hp.self_of_nhds hlog)).mul_const q⁻¹).fun_add (hΦ.const_mul (-(b * n * p * q⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one p hu]
  field_simp
  ring

theorem rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.heads rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D)
    (A : PowerAlgebraLaws I P) (G : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.conditions rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.body
      rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.result rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨hp1, -, -, hb, -, hn0⟩ := hcs
  obtain ⟨⟨⟨hq, hD⟩, ⟨hn, hl⟩, hp⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hcn := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcn
  have hxn := right_ne_zero_of_mul hcn
  have hlog : HasDerivAt (fun v => a + b * I.ln (c * P.pow v n)) (b * n / t) t := by
    refine (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_pow_div hn.self_of_nhds).const_mul c)).const_mul b).const_add a).congr_deriv ?_
    field_simp
  have hp' := hp.mono fun _ h => K.defined_add_one h
  have hp0 : p + 1 ≠ 0 := fun h => oc.ne _ _ hp1 (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hL.fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n))
    hp'.self_of_nhds hlog)).mul_const ((p + 1)⁻¹ * (n⁻¹ * b⁻¹))).fun_add
    (hΦ.const_mul (-(q * ((p + 1)⁻¹ * (n⁻¹ * b⁻¹)))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_one p hu]
  field_simp
  ring

theorem rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.heads rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E) ⟨StrictOrderLaws.real.ne, StrictOrderLaws.real.trans⟩⟩

theorem rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (lc : PolyLogDerivativeLaws I L D) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.conditions rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.body
      rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.result rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun _ hE => rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (PolyLogDerivativeLaws.real hE)⟩

theorem rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun _ hE => rubi03_01_05Rule058XPowerTimesPolylogOfXPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (PolyLogDerivativeLaws.complex hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction` over ℂ, off the branch cuts. -/
theorem rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.heads rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) polyLog_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction]) (by simp [rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction])
      (by decide) (by decide))
    fun E hE => rubi03_01_05Rule055PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (PolyLogDerivativeLaws.complex_away_from_log_cut hE) (InterpretationLaws.complex_away_from_log_cut E).alg
      (LogDerivativeLaws.complex_away_from_log_cut E)

/-- `rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction` over ℂ, off the branch cuts. -/
theorem rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.heads rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) polyLog_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction]) (by simp [rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction])
      (by decide) (by decide))
    fun E hE => rubi03_01_05Rule056PolylogOfXPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (PolyLogDerivativeLaws.complex_away_from_log_cut hE) (InterpretationLaws.complex_away_from_log_cut E).alg
      (LogDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
