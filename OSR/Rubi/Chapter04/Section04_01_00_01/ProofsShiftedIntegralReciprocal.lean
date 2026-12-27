module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralScaledReciprocal
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Integral powers at cuts of scaled reciprocal trig functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The reciprocal target is defined everywhere at integral order on the source domain. -/
def rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder : CalculusRule :=
  { rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder"
    offCutComplex := []
    conditions := [.int (.var "n")] }

noncomputable def rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder.heads rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder] at hc
  obtain ⟨j, hj⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder] at hF
    slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    let g := env "b"
    let u := g * I.fn .sec z
    let w := g * I.cos z
    have hd : P.powDefined u (env "n") := hF.2.2
    have hg := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hs : I.cos z ≠ 0 := L.fn.sec_ne _ (by grind)
    have he : u * w = g ^ 2 := by
      dsimp only [u, w]
      rw [L.fn.sec_eq]
      dsimp only [I] at *
      ring_nf
      simp [mul_inv_cancel₀, hs]
    have key := L.integral_scaled_reciprocal hd hg he
    have hp := key.2 j
    have hq := key.2 (j + 1)
    have hshift : (↑(j + 1 : ℤ) : ℂ) = (j : ℂ) + 1 := by push_cast; rfl
    rw [hshift] at hq
    have hfac : (g ^ 2)⁻¹ * P.pow w ((j : ℂ) + 1) * P.pow u ((j : ℂ) + 1) = P.pow g ((2*j : ℤ) : ℂ) := by
      rw [mul_right_comm, mul_assoc, hq.2.2.2, L.pow.pow_int, L.pow.pow_int,
        show (2 * (j + 1) : ℤ) = 2 + 2*j by ring, zpow_add₀ hg, zpow_ofNat,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hg), one_mul]
    dsimp only [u, w, g, z, I, P] at hq hfac
    dsimp only [u, w, g, z, I, P] at hp
    exact And.intro hF (And.intro hg (And.intro hp.2.1 (And.intro (L.pow_ne hp.2.1)
      (And.intro hq.1 (And.intro hq.2.1 (And.intro hp.2.2.2 hfac))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder]
  slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, hg, dw, hw, du, dw₁, ep, fac⟩ := near.self_of_nhds
  simp only [hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · exact ⟨⟨pow_ne_zero 2 hg, dw₁⟩, hF.2.1, du⟩
  · exact (hasDerivAt_const t (P.pow (env "b") ((2 * j : ℤ) : ℂ))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, h⟩ => by
        simpa using h)
  · rw [one_mul, fac, ← ep]
    field_simp


noncomputable def integralScaledReciprocalSample04010001Rule028 (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) / 4 else if s = "b" then -1 else 1

theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder_instance :
    IntegralCutPointInstance rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex.head! integralScaledReciprocalSample04010001Rule028 0 := by
  reciprocal_trig_sample [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingIntegralReciprocalOrder, rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts, integralScaledReciprocalSample04010001Rule028]

end OSR.Rubi
