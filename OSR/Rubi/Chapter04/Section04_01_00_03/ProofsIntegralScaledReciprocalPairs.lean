module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralScaledReciprocal
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Integral powers at cuts of scaled reciprocal trig functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Both reciprocal target powers are defined at their integral orders without cuts. -/
def rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders : CalculusRule :=
  { rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders"
    offCutComplex := []
    conditions := [.int (.var "m"), .int (.var "n")] }

noncomputable def rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders.heads rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders] at hc
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders] at hF
    slope_values [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingAwayFromBranchCuts] at hF
    let q := env "e" + env "f" * x
    let u := env "a" * I.fn .csc q
    let v := env "b" * I.fn .sec q
    let w := env "a" * I.sin q
    let z := env "b" * I.cos q
    have hu : P.powDefined u (env "m") := hF.1.2
    have hv : P.powDefined v (env "n") := hF.2.2
    have ha := left_ne_zero_of_mul (L.pow.ne_zero _ _ hu)
    have hb := left_ne_zero_of_mul (L.pow.ne_zero _ _ hv)
    have hs : I.sin q ≠ 0 := L.fn.csc_ne _ hF.1.1
    have hc : I.cos q ≠ 0 := L.fn.sec_ne _ hF.2.1
    have huw : u*w = env "a" ^ 2 := by
      dsimp only [u, w]
      rw [L.fn.csc_eq]
      dsimp only [I] at *
      ring_nf
      simp [mul_inv_cancel₀, hs]
    have hvz : v*z = env "b" ^ 2 := by
      dsimp only [v, z]
      rw [L.fn.sec_eq]
      dsimp only [I] at *
      ring_nf
      simp [mul_inv_cancel₀, hc]
    have ku := (L.integral_scaled_reciprocal hu ha huw).2
    have kv := (L.integral_scaled_reciprocal hv hb hvz).2
    have equ := (ku j).2.2.2
    have eqv := (kv k).2.2.2
    have dw := L.pow_neg_defined (ku j).2.1
    have dz := L.pow_neg_defined (kv k).2.1
    have fac : P.pow u ↑j * P.pow v ↑k * P.pow w ↑j * P.pow z ↑k =
        P.pow (env "a") ((2*j : ℤ) : ℂ) * P.pow (env "b") ((2*k : ℤ) : ℂ) := by
      rw [mul_right_comm (P.pow u ↑j), equ, mul_assoc, eqv]
    have ew := L.pow_neg (ku j).2.1
    have ez := L.pow_neg (kv k).2.1
    have nw := L.pow_ne (ku j).2.1
    have nz := L.pow_ne (kv k).2.1
    have hs := And.intro (ku j).1 (And.intro (ku j).2.1 (And.intro (kv k).1 (kv k).2.1))
    dsimp only [u, v, w, z, q, P, I] at hs
    dsimp only [u, v, w, z, q, P, I] at equ eqv dw dz fac ew ez nw nz
    exact And.intro hF (And.intro hb (And.intro hs (And.intro dw (And.intro dz
      (And.intro ew (And.intro ez (And.intro nw (And.intro nz (And.intro equ (And.intro eqv fac))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders]
  slope_values [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, hb, hs, dw, dz, ew, ez, nw, nz, equ, eqv, fac⟩ := near.self_of_nhds
  simp only [hj, hk, neg_one_mul]
  refine ⟨by tauto, ?_, ?_, ?_⟩
  · tauto
  · exact (hasDerivAt_const t (P.pow (env "a") ((2*j : ℤ) : ℂ) * P.pow (env "b") ((2*k : ℤ) : ℂ))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ => by simpa only [neg_one_mul] using h)
  · rw [fac, ew, ez, ← equ, ← eqv]
    field_simp

noncomputable def integralPairedReciprocalSample (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) / 4 else if s = "a" || s = "b" then -1 else 1

theorem rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders_cut_sine_instance :
    IntegralCutPointInstance rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex[0]! integralPairedReciprocalSample 0 := by
  reciprocal_trig_sample [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders, rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingAwayFromBranchCuts, integralPairedReciprocalSample]

theorem rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders_cut_cosine_instance :
    IntegralCutPointInstance rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex[1]! integralPairedReciprocalSample 0 := by
  reciprocal_trig_sample [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingIntegralReciprocalOrders, rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingAwayFromBranchCuts, integralPairedReciprocalSample]

/-- Both reciprocal target powers are defined at their integral orders without cuts. -/
def rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders : CalculusRule :=
  { rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders"
    offCutComplex := []
    conditions := [.int (.var "m"), .int (.var "n")] }

noncomputable def rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders.heads rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders] at hc
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders] at hF
    slope_values [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingAwayFromBranchCuts] at hF
    let q := env "e" + env "f" * x
    let u := env "a" * I.fn .csc q
    let v := env "b" * I.fn .sec q
    let w := env "a" * I.sin q
    let z := env "b" * I.cos q
    have hu : P.powDefined u (env "m") := hF.1.2
    have hv : P.powDefined v (env "n") := hF.2.2
    have ha := left_ne_zero_of_mul (L.pow.ne_zero _ _ hu)
    have hb := left_ne_zero_of_mul (L.pow.ne_zero _ _ hv)
    have hs : I.sin q ≠ 0 := L.fn.csc_ne _ hF.1.1
    have hc : I.cos q ≠ 0 := L.fn.sec_ne _ hF.2.1
    have huw : u*w = env "a" ^ 2 := by
      dsimp only [u, w]
      rw [L.fn.csc_eq]
      dsimp only [I] at *
      ring_nf
      simp [mul_inv_cancel₀, hs]
    have hvz : v*z = env "b" ^ 2 := by
      dsimp only [v, z]
      rw [L.fn.sec_eq]
      dsimp only [I] at *
      ring_nf
      simp [mul_inv_cancel₀, hc]
    have ku := (L.integral_scaled_reciprocal hu ha huw).2
    have kv := (L.integral_scaled_reciprocal hv hb hvz).2
    have equ := (ku j).2.2.2
    have eqv := (kv k).2.2.2
    have dw := L.pow_neg_defined (ku j).2.1
    have dz := L.pow_neg_defined (kv k).2.1
    have su := ku (j - 1)
    have sv := kv (k + 1)
    have ej : (↑(j - 1 : ℤ) : ℂ) = ↑j + -1 * 1 := by push_cast; ring
    have ek : (↑(k + 1 : ℤ) : ℂ) = ↑k + 1 := by push_cast; rfl
    have fac : (env "a" ^ 2 * (env "b" ^ 2)⁻¹) * P.pow u (↑j + -1 * 1) * P.pow v (↑k + 1) *
        P.pow w (↑j + -1 * 1) * P.pow z (↑k + 1) =
        P.pow (env "a") ((2*j : ℤ) : ℂ) * P.pow (env "b") ((2*k : ℤ) : ℂ) := by
      rw [← ej, ← ek]
      calc
        _ = (env "a" ^ 2 * (env "b" ^ 2)⁻¹) * (P.pow u ↑(j - 1) * P.pow w ↑(j - 1)) *
            (P.pow v ↑(k + 1) * P.pow z ↑(k + 1)) := by ring
        _ = _ := by
          rw [su.2.2.2, sv.2.2.2, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int,
            show (2 * (j - 1) : ℤ) = 2*j - 2 by ring, show (2 * (k + 1) : ℤ) = 2*k + 2 by ring,
            zpow_sub₀ ha, zpow_add₀ hb]
          field_simp
    have ew := L.pow_neg (ku j).2.1
    have ez := L.pow_neg (kv k).2.1
    have nw := L.pow_ne (ku j).2.1
    have nz := L.pow_ne (kv k).2.1
    rw [ej] at su
    rw [ek] at sv
    have hs := And.intro su.1 (And.intro su.2.1 (And.intro sv.1 sv.2.1))
    dsimp only [u, v, w, z, q, P, I] at hs
    dsimp only [u, v, w, z, q, P, I] at equ eqv dw dz fac ew ez nw nz
    exact And.intro hF (And.intro hb (And.intro hs (And.intro dw (And.intro dz
      (And.intro ew (And.intro ez (And.intro nw (And.intro nz (And.intro equ (And.intro eqv fac))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders]
  slope_values [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, hb, hs, dw, dz, ew, ez, nw, nz, equ, eqv, fac⟩ := near.self_of_nhds
  simp only [hj, hk, neg_one_mul]
  have hb2 := pow_ne_zero 2 hb
  simp only [mul_one] at hs fac ⊢
  refine ⟨by tauto, ?_, ?_, ?_⟩
  · tauto
  · exact (hasDerivAt_const t (P.pow (env "a") ((2*j : ℤ) : ℂ) * P.pow (env "b") ((2*k : ℤ) : ℂ))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ => by simpa only [neg_one_mul] using h)
  · rw [fac, ew, ez, ← equ, ← eqv]
    field_simp

theorem rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders_cut_sine_instance :
    IntegralCutPointInstance rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex[0]! integralPairedReciprocalSample 0 := by
  reciprocal_trig_sample [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders, rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingAwayFromBranchCuts, integralPairedReciprocalSample]

theorem rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders_cut_cosine_instance :
    IntegralCutPointInstance rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex[1]! integralPairedReciprocalSample 0 := by
  reciprocal_trig_sample [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingIntegralReciprocalOrders, rubi04_01_00_03Rule013CscPowerTimesSecPowerRewritingAwayFromBranchCuts, integralPairedReciprocalSample]

end OSR.Rubi
