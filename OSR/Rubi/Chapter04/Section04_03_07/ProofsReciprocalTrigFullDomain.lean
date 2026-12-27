module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedOffCutFactor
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
def rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain : CalculusRule :=
  { rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts with
    id := "integration.rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain] at hF
    slope_values [rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.fn .sec (z) * (env "d")⁻¹ = (env "d" * I.cos (z))⁻¹ := by
      rw [L.fn.sec_eq, mul_inv_rev]
    have hd : P.powDefined (env "d" * I.cos (z)) (env "m") := hF.1
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain]
  slope_values [rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts]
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
    rw [hnval]

/-- The reciprocal power needs no additional slit test on the source domain. -/
def rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain : CalculusRule :=
  { rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts with
    id := "integration.rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain] at hF
    slope_values [rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.tan (z) * (env "d")⁻¹ = (env "d" * I.fn .cot (z))⁻¹ := by
      rw [L.fn.tan_eq, L.fn.cot_eq, mul_inv_rev, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .cot (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain]
  slope_values [rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  have hcos : I.cos (env "e" + env "f" * t) ≠ 0 := by
    intro he
    have hn := right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1.2)
    exact hn (by rw [L.fn.cot_eq, he, zero_mul])
  have hdom := L.fn.tan_of _ hcos
  simp only [neg_one_mul] at *
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hnval]

/-- The reciprocal power needs no additional slit test on the source domain. -/
def rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain : CalculusRule :=
  { rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts with
    id := "integration.rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain] at hF
    slope_values [rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.sin (z) * (env "d")⁻¹ = (env "d" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .csc (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain]
  slope_values [rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  simp only [neg_one_mul] at *
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hnval]

noncomputable def reciprocalTrigSample040307Rule013 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040307Rule013 0 := by
  reciprocal_trig_sample [rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain, rubi04_03_07Rule013CosPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts, reciprocalTrigSample040307Rule013]

noncomputable def reciprocalTrigSample040307Rule018 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040307Rule018 0 := by
  reciprocal_trig_sample [rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain, rubi04_03_07Rule018CotPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts, reciprocalTrigSample040307Rule018]

noncomputable def reciprocalTrigSample040307Rule025 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040307Rule025 0 := by
  reciprocal_trig_sample [rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingFullSourceDomain, rubi04_03_07Rule025CscPowerTimesPowerOfBinomialInTanRewritingAwayFromBranchCuts, reciprocalTrigSample040307Rule025]

end OSR.Rubi
