module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalPowerAcrossCut
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Reciprocal trigonometric powers on the source domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The reciprocal power needs no additional slit test on the source domain. -/
def rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain : CalculusRule :=
  { rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain.heads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain] at hF
    slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.fn .sec (z) * (env "a")⁻¹ = (env "a" * I.cos (z))⁻¹ := by
      rw [L.fn.sec_eq, mul_inv_rev]
    have hd : P.powDefined (env "a" * I.cos (z)) (env "m") := hF.1
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain]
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

/-- The reciprocal power needs no additional slit test on the source domain. -/
def rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain : CalculusRule :=
  { rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain.heads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain] at hF
    slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.sin (z) * (env "a")⁻¹ = (env "a" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "a" * I.fn .csc (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain]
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

noncomputable def reciprocalTrigSample04010002Rule015 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "a" then -1 else 1

theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample04010002Rule015 0 := by
  reciprocal_trig_sample [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingFullSourceDomain, rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts, reciprocalTrigSample04010002Rule015]

noncomputable def reciprocalTrigSample04010002Rule031 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "a" then -1 else 1

theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample04010002Rule031 0 := by
  reciprocal_trig_sample [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingFullSourceDomain, rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts, reciprocalTrigSample04010002Rule031]

end OSR.Rubi
