module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutFactor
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
def rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain : CalculusRule :=
  { rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain] at hF
    slope_values [rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.cos (z) * (env "d")⁻¹ = (env "d" * I.fn .sec (z))⁻¹ := by
      rw [L.fn.sec_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .sec (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain]
  slope_values [rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts]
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

/-- The reciprocal power needs no additional slit test on the source domain. -/
def rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain : CalculusRule :=
  { rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain] at hF
    slope_values [rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.tan (z) * (env "d")⁻¹ = (env "d" * I.fn .cot (z))⁻¹ := by
      rw [L.fn.tan_eq, L.fn.cot_eq, mul_inv_rev, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .cot (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain]
  slope_values [rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts]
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
def rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain : CalculusRule :=
  { rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain] at hF
    slope_values [rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.sin (z) * (env "d")⁻¹ = (env "d" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .csc (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain]
  slope_values [rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts]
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

noncomputable def reciprocalTrigSample040107Rule072 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040107Rule072 0 := by
  reciprocal_trig_sample [rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain, rubi04_01_07Rule072SecPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts, reciprocalTrigSample040107Rule072]

noncomputable def reciprocalTrigSample040107Rule071 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040107Rule071 0 := by
  reciprocal_trig_sample [rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain, rubi04_01_07Rule071CotPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts, reciprocalTrigSample040107Rule071]

noncomputable def reciprocalTrigSample040107Rule074 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040107Rule074 0 := by
  reciprocal_trig_sample [rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingFullSourceDomain, rubi04_01_07Rule074CscPowerTimesPowerOfBinomialInSinRewritingAwayFromBranchCuts, reciprocalTrigSample040107Rule074]

end OSR.Rubi
