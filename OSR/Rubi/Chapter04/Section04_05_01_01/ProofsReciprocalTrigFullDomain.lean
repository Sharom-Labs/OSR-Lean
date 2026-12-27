module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedOffCutFactor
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
def rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain : CalculusRule :=
  { rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain"
    conditions := []
    offCutComplex := [] }

noncomputable def rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain.heads rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain .complex := by
  refine ⟨by simp [rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  have hk : ∃ j : ℤ, (1 : ℂ) = j := ⟨1, by norm_num⟩
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain] at hF
    slope_values [rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts] at hF
    let z := env "c" + env "d" * x
    have hv : I.sin (z) * (env "b")⁻¹ = (env "b" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "b" * I.fn .csc (z)) (env "n") := hF.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := L.reciprocal_power_factor (PowerIdentities.complexWithHeads E) hv hd hk
    simp only [mul_one] at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain]
  slope_values [rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · simp [hfac, hpval]

theorem rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain.heads rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain .complex := .of_off_all_cuts (by decide) rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain_holds_off_all_cuts

noncomputable def reciprocalTrigSample04050101Rule007 (s : String) : ℂ :=
  if s = "c" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "b" then -1 else 1

theorem rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain_instance :
    IntegralCutPointInstance rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts.offCutComplex.head! reciprocalTrigSample04050101Rule007 0 := by
  reciprocal_trig_sample [rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain, rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts, reciprocalTrigSample04050101Rule007]

end OSR.Rubi
