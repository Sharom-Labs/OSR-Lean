module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRule004
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult

@[expose] public section

/-! # Rubi section 3.3: a locally constant logarithm, over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.3 #4 for all `c, d ≠ 0`, off the branch cuts. -/
theorem rubi03_03Rule004LinearInLogOfLinearOverXReductionCorrected_holds_complex : rubi03_03Rule004LinearInLogOfLinearOverXReductionCorrected.HoldsForAllExponentsWithHeads rubi03_03Rule004LinearInLogOfLinearOverXReductionCorrected.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule004LinearInLogOfLinearOverXReductionCorrected.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_03Rule004LinearInLogOfLinearOverXReductionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_eq_zero] at hcs hF he
      have v1 : HasNonzeroDerivativeNear t fun v => env "d" + env "e" * v := ((HasNonzeroDerivativeNear.var t).const_mul hcs.2.2).const_add _
      have v2 : HasNonzeroDerivativeNear t fun v => 1 + env "e" * (env "d")⁻¹ * v :=
        ((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero hcs.2.2 (inv_ne_zero hcs.2.1))).const_add _
      rcases he with rfl | rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers], (v1.const_mul hcs.1).congr fun v => by simp [evalWithPowers, Function.update]⟩
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers, hcs.2.1], v2.congr fun v => by
          simp [evalWithPowers, K.pow_neg_one]; ring⟩
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers], (HasNonzeroDerivativeNear.var t).congr fun v => by simp [evalWithPowers, Function.update]⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule004LinearInLogOfLinearOverXReductionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_eq_zero] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨c0, d0, e0⟩ := hcs
    have w := hF.self_of_nhds
    have z := hD.self_of_nhds
    have x0 : ∀ v, (¬v = 0 ∨ (powerAwayFromLogCut E).powDefined v (-1)) → v ≠ 0 := fun v h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
    have y0 := Complex.slitPlane_ne_zero z.1
    have s0 := right_ne_zero_of_mul y0
    have h1 := hasDerivAt_fun_comp (f := fun v => c * (d + e * v)) (L.ln _ z.1)
      ((((hasDerivAt_id' t).const_mul e).const_add d).const_mul c)
    have h2 := hasDerivAt_fun_comp (f := fun v => 1 + e * v * d⁻¹) (L.ln _ z.2.1)
      ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1)
    have h3 := L.ln _ z.2.2
    refine ⟨(hF.and hD).mono fun v w => ⟨⟨.inl d0, w.2.2.1⟩, w.1.2⟩, fun Φ hΦ =>
      ⟨(hF.and hD).mono fun v w => ⟨⟨w.1.1, .inl d0, w.2.2.1⟩, w.2.2.2⟩, ?_⟩⟩
    refine (((((h1.fun_add h2.fun_neg).const_mul b).const_add a).fun_mul h3).fun_add (hΦ.const_mul b)).congr_deriv ?_
    have e1 : (c * (d + e * t))⁻¹ * (c * (e * 1)) + -((1 + e * t * d⁻¹)⁻¹ * (e * 1 * d⁻¹)) = 0 := by
      rw [show 1 + e * t * d⁻¹ = (d + e * t) * d⁻¹ by field_simp]
      field_simp
      ring
    rw [e1]
    ring

end OSR.Rubi
