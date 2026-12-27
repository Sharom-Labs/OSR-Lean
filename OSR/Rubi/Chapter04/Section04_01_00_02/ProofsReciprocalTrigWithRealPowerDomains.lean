module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedOffCutFactor
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRule
import OSR.Toolkit.ReciprocalPowerAcrossCut

@[expose] public section

/-! # Real reciprocal trigonometric powers with arbitrary splits at nonintegral orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A positive real base allows every real exponent split in the reciprocal identity. -/
private theorem real_reciprocal_power_factor (E : HeadInterpretation ℝ) {u v p K : ℝ} (hv : v = u⁻¹)
    (hu : (PowerExtension.realWithHeads E).powDefined u p) (hK : (∃ k : ℤ, K = k) ∨ ¬ ∃ k : ℤ, p = k) :
    let P := PowerExtension.realWithHeads E
    let e := p + -1 * K
    v ≠ 0 ∧ P.powDefined u e ∧ P.powDefined v e ∧ P.powDefined v p ∧ P.powDefined v (-p) ∧
      P.pow v p ≠ 0 ∧ (P.pow v p)⁻¹ = P.pow u p ∧ P.pow v (-p) = P.pow u p ∧
      P.pow u e * P.pow v e = 1 := by
  rcases hK with hk | hp
  · exact (InterpretationLaws.realWithHeads E).reciprocal_power_factor (PowerIdentities.realWithHeads E) hv hu hk
  have h : 0 < u := RealRule.pos_of_not_int hp hu
  subst v
  have hinv := inv_pos.mpr h
  dsimp only
  change u⁻¹ ≠ 0 ∧ _ ∧ _ ∧ _ ∧ _ ∧ (u⁻¹ ^ p : ℝ) ≠ 0 ∧ _
  refine ⟨hinv.ne', .inl h, .inl hinv, .inl hinv, .inl hinv, (Real.rpow_pos_of_pos hinv _).ne', ?_, ?_, ?_⟩
  · change ((u⁻¹) ^ p)⁻¹ = u ^ p
    rw [Real.inv_rpow h.le, inv_inv]
  · change (u⁻¹) ^ (-p) = u ^ p
    rw [Real.inv_rpow h.le, Real.rpow_neg h.le, inv_inv]
  · change u ^ (p + -1 * K) * (u⁻¹) ^ (p + -1 * K) = 1
    rw [Real.inv_rpow h.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos h _).ne']

/-- In the real reciprocal identity, a nonintegral m needs no integer split. -/
def rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains : CalculusRule :=
  { rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:13"
    offCutComplex := []
    conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains.heads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains .real := by
  refine ⟨by simp [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains] at hc
  obtain ⟨hdK, hc⟩ := hc
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hdK
  have hk : (∃ j : ℤ, I.ext.fn "k" [env "m"] = j) ∨ ¬ ∃ j : ℤ, env "m" = j :=
    hc.imp (fun h => h.2) id
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains] at hF
    slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.fn .sec (z) * (env "a")⁻¹ = (env "a" * I.cos (z))⁻¹ := by
      rw [L.fn.sec_eq, mul_inv_rev]
    have hd : P.powDefined (env "a" * I.cos (z)) (env "m") := hF.1
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := real_reciprocal_power_factor E hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithRealReciprocalDomains]
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  have hcos : I.cos (env "e" + env "f" * t) ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1)
  have hdom := L.fn.sec_of _ hcos
  simp only [neg_one_mul] at *
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hpval]
    ring

/-- In the real reciprocal identity, a nonintegral m needs no integer split. -/
def rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains : CalculusRule :=
  { rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:28"
    offCutComplex := []
    conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains.heads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains .real := by
  refine ⟨by simp [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains] at hc
  obtain ⟨hdK, hc⟩ := hc
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hdK
  have hk : (∃ j : ℤ, I.ext.fn "k" [env "m"] = j) ∨ ¬ ∃ j : ℤ, env "m" = j :=
    hc.imp (fun h => h.2) id
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains] at hF
    slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.sin (z) * (env "a")⁻¹ = (env "a" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "a" * I.fn .csc (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := real_reciprocal_power_factor E hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithRealReciprocalDomains]
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  simp only [neg_one_mul] at *
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hpval]
    ring

end OSR.Rubi
