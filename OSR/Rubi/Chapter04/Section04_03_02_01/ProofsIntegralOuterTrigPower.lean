module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegralProductPower
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Integral outer orders of trigonometric powers with a multiplier -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral outer order the scaled inner power needs no slit test. -/
def rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder"
    conditions := [.int (.var "n"), .int (.fn "k" (.args [.var "n"]))]
    offCutComplex := [] }

noncomputable def rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder.heads rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "c") hp ⟨j, hj⟩ hF.2.1.2 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.2.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder]
  slope_values [rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  rw [mul_comm (env "n") (env "p")]
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "c") (env "n"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralTrigCarrySample04030201Rule059 (s : String) : ℂ :=
  if s = "e" then ((Real.pi : ℂ) / 4) else if s = "d" then -1 else 1

theorem rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex.head! integralTrigCarrySample04030201Rule059 0 := by
  reciprocal_trig_sample [rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingIntegralOuterOrder, rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAwayFromBranchCuts, integralTrigCarrySample04030201Rule059]

end OSR.Rubi
