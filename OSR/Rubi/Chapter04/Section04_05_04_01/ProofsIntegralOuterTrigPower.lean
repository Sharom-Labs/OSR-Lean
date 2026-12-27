module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedOffCutFactor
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
def rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder"
    conditions := [.int (.var "m"), .int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder.heads rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "a") hp ⟨j, hj⟩ hF.1.1.2 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.1.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder]
  slope_values [rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  rw [mul_comm (env "m") (env "p")]
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "a") (env "m"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralTrigCarrySample04050401Rule030 (s : String) : ℂ :=
  if s = "e" then ((Real.pi : ℂ) / 4) else if s = "b" then -1 else 1

theorem rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts.offCutComplex.head! integralTrigCarrySample04050401Rule030 0 := by
  reciprocal_trig_sample [rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingIntegralOuterOrder, rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts, integralTrigCarrySample04050401Rule030]

/-- At integral outer order the scaled inner power needs no slit test. -/
def rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder"
    conditions := [.int (.var "m"), .int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder.heads rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "a") hp ⟨j, hj⟩ hF.1.1.2 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.1.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder]
  slope_values [rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  rw [mul_comm (env "m") (env "p")]
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "a") (env "m"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralTrigCarrySample04050401Rule031 (s : String) : ℂ :=
  if s = "e" then ((Real.pi : ℂ) / 4) else if s = "b" then -1 else 1

theorem rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts.offCutComplex.head! integralTrigCarrySample04050401Rule031 0 := by
  reciprocal_trig_sample [rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingIntegralOuterOrder, rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts, integralTrigCarrySample04050401Rule031]

/-- At integral outer order the scaled inner power needs no slit test. -/
def rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder"
    conditions := [.int (.var "m"), .int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder.heads rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "a") hp ⟨j, hj⟩ hF.1.1.2 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.1.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder]
  slope_values [rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  rw [mul_comm (env "m") (env "p")]
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "a") (env "m"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralTrigCarrySample04050401Rule029 (s : String) : ℂ :=
  if s = "e" then ((Real.pi : ℂ) / 4) else if s = "b" then -1 else 1

theorem rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts.offCutComplex.head! integralTrigCarrySample04050401Rule029 0 := by
  reciprocal_trig_sample [rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingIntegralOuterOrder, rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts, integralTrigCarrySample04050401Rule029]

/-- At integral outer order the scaled inner power needs no slit test. -/
def rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder"
    conditions := [.int (.var "m"), .int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder.heads rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "a") hp ⟨j, hj⟩ hF.1.1.2 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.1.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder]
  slope_values [rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  rw [mul_comm (env "m") (env "p")]
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "a") (env "m"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralTrigCarrySample04050401Rule028 (s : String) : ℂ :=
  if s = "e" then ((Real.pi : ℂ) / 4) else if s = "b" then -1 else 1

theorem rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts.offCutComplex.head! integralTrigCarrySample04050401Rule028 0 := by
  reciprocal_trig_sample [rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingIntegralOuterOrder, rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts, integralTrigCarrySample04050401Rule028]

end OSR.Rubi
