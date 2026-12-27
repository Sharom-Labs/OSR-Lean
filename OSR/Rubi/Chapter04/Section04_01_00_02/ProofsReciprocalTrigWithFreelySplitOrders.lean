module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedOffCutFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ReciprocalPowerAcrossCut
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Reciprocal trigonometric powers with freely split orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem reciprocal_factor_with_order_split (E : HeadInterpretation ℂ) {u v p K : ℂ}
    (hv : v = u⁻¹) (hu : (PowerExtension.complexWithHeads E).powDefined u p)
    (h : (∃ k : ℤ, K = k) ∨ ¬ ∃ k : ℤ, p = k) :
    let P := PowerExtension.complexWithHeads E
    let e := p + -1 * K
    v ≠ 0 ∧ P.powDefined u e ∧ P.powDefined v e ∧ P.powDefined v p ∧ P.powDefined v (-p) ∧
      P.pow v p ≠ 0 ∧ (P.pow v p)⁻¹ = P.pow u p ∧ P.pow v (-p) = P.pow u p ∧
      P.pow u e * P.pow v e = 1 := by
  let L := InterpretationLaws.complexWithHeads E
  rcases h with hi | hn
  · exact L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hu hi
  subst v
  have hs : u ∈ Complex.slitPlane := hu.resolve_right fun h => hn h.2
  have ht := inv_mem_slitPlane hs
  dsimp only
  refine ⟨Complex.slitPlane_ne_zero ht, .inl hs, .inl ht, .inl ht, .inl ht, L.pow_ne (.inl ht), ?_, ?_, ?_⟩

  · change ((u⁻¹) ^ p)⁻¹ = u ^ p
    rw [Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hs), inv_inv]
  · change (u⁻¹) ^ (-p) = u ^ p
    rw [Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hs), Complex.cpow_neg, inv_inv]
  · change u ^ (p + -1 * K) * (u⁻¹) ^ (p + -1 * K) = 1
    rw [Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hs), mul_inv_cancel₀]
    exact L.pow_ne (.inl hs)

/-- The reciprocal bases are already off the cut at nonintegral source order. -/
def rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders : CalculusRule :=
  { rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:13"
    offCutComplex := []
    conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders.heads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  have hdk := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.1
  have ho := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.2.1
  have hdK : I.ext.fnDefined "k" [env "m"] := hdk.2
  have hk : (∃ k : ℤ, I.ext.fn "k" [env "m"] = k) ∨ ¬ ∃ k : ℤ, env "m" = k := by
    rcases ho with hi | hn
    · exact .inl (hi.2.imp fun k h => (I.toInt?_eq _ _).1 h)
    · exact .inr fun ⟨k, h⟩ => hn.2 ⟨k, (I.toInt?_eq _ _).2 h⟩
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders] at hF
    slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.fn .sec (z) * (env "a")⁻¹ = (env "a" * I.cos (z))⁻¹ := by
      rw [L.fn.sec_eq, mul_inv_rev]
    have hd : P.powDefined (env "a" * I.cos (z)) (env "m") := hF.1
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := reciprocal_factor_with_order_split E hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders]
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  have hcos : I.cos (env "e" + env "f" * t) ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1)
  have hdom := L.fn.sec_of _ hcos
  simp only [neg_one_mul] at *
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hpval]
    ring

/-- The reciprocal bases are already off the cut at nonintegral source order. -/
def rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders : CalculusRule :=
  { rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:28"
    offCutComplex := []
    conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders.heads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  have hdk := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.1
  have ho := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.2.1
  have hdK : I.ext.fnDefined "k" [env "m"] := hdk.2
  have hk : (∃ k : ℤ, I.ext.fn "k" [env "m"] = k) ∨ ¬ ∃ k : ℤ, env "m" = k := by
    rcases ho with hi | hn
    · exact .inl (hi.2.imp fun k h => (I.toInt?_eq _ _).1 h)
    · exact .inr fun ⟨k, h⟩ => hn.2 ⟨k, (I.toInt?_eq _ _).2 h⟩
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders] at hF
    slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.sin (z) * (env "a")⁻¹ = (env "a" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "a" * I.fn .csc (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := reciprocal_factor_with_order_split E hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders]
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  simp only [neg_one_mul] at *
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hpval]
    ring

private theorem half_not_int : ¬ ∃ j : ℤ, (2 : ℂ)⁻¹ = j := by
  rintro ⟨j, h⟩
  have hr : (1 / 2 : ℝ) = j := by simpa using congrArg Complex.re h
  have h₀ : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < j by linarith)
  have h₁ : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  omega

/-- Nonintegral source and split orders at a positive cosine or cosecant. -/
theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders_instance :
    let r := rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi : ℂ) / 4 else if s = "m" then 1 / 2 else if s = "f" then 0 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers I P (Function.update env "x" x) r.body := by
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hsC : (↑(Real.sqrt 2) / 2 : ℂ) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.ofReal_mem_slitPlane.2 hs
  simp [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingWithFreelySplitOrders, rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, not_exists.mp half_not_int,
    reciprocal_sample_tan, reciprocal_sample_cos, reciprocal_sample_csc, reciprocal_sample_sin,
    Complex.ofReal_mem_slitPlane, hsC, hs, hs.ne']

/-- Nonintegral source and split orders at a positive cosine or cosecant. -/
theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders_instance :
    let r := rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi : ℂ) / 4 else if s = "m" then 1 / 2 else if s = "f" then 0 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers I P (Function.update env "x" x) r.body := by
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hsC : (↑(Real.sqrt 2) / 2 : ℂ) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.ofReal_mem_slitPlane.2 hs
  simp [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingWithFreelySplitOrders, rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, not_exists.mp half_not_int,
    reciprocal_sample_tan, reciprocal_sample_cos, reciprocal_sample_csc, reciprocal_sample_sin,
    Complex.ofReal_mem_slitPlane, hsC, hs, hs.ne']

end OSR.Rubi
