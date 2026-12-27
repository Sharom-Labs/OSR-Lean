module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedOffCutFactor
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
def rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain : CalculusRule :=
  { rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain] at hF
    slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.fn .sec (z) * (env "d")⁻¹ = (env "d" * I.cos (z))⁻¹ := by
      rw [L.fn.sec_eq, mul_inv_rev]
    have hd : P.powDefined (env "d" * I.cos (z)) (env "m") := hF.1
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain]
  slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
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
def rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain : CalculusRule :=
  { rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain] at hF
    slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.sin (z) * (env "d")⁻¹ = (env "d" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .csc (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain]
  slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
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
def rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain : CalculusRule :=
  { rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain"
    conditions := [.int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain] at hc
  obtain ⟨_, hk⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain] at hF
    slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.tan (z) * (env "d")⁻¹ = (env "d" * I.fn .cot (z))⁻¹ := by
      rw [L.fn.tan_eq, L.fn.cot_eq, mul_inv_rev, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .cot (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain]
  slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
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

noncomputable def reciprocalTrigSample040507Rule018 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040507Rule018 0 := by
  reciprocal_trig_sample [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain, rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts, reciprocalTrigSample040507Rule018]

noncomputable def reciprocalTrigSample040507Rule032 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040507Rule032 0 := by
  reciprocal_trig_sample [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain, rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts, reciprocalTrigSample040507Rule032]

noncomputable def reciprocalTrigSample040507Rule026 (s : String) : ℂ :=
  if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "d" then -1 else 1

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample040507Rule026 0 := by
  reciprocal_trig_sample [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingFullSourceDomain, rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts, reciprocalTrigSample040507Rule026]

end OSR.Rubi
