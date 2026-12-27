module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegralProductPower
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral outer powers of scaled trigonometric powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- An integral outer exponent distributes over the scaled trigonometric power. -/
def rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder.heads rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "b") hp ⟨j, hj⟩ hF.1.2 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder]
  slope_values [rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "b") (env "p"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]

/-- An integral outer exponent distributes over the scaled trigonometric power. -/
def rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))]
    offCutComplex := [] }

noncomputable def rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder.heads rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "b") hp ⟨j, hj⟩ hF.2.1.2 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.2.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder]
  slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "b") (env "p"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralOuterSecSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "e" then 0 else 1

theorem rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.offCutComplex.head! integralOuterSecSample 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_07Rule004SecPowerRewritingIntegralOuterOrder, rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts]
  · norm_num [integralOuterSecSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · norm_num [integralOuterSecSample]
    have hn : ∀ᶠ x : ℂ in 𝓝 0, Complex.cos x ≠ 0 :=
      Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    exact ⟨hn, hn.mono fun _ hx => Or.inr ⟨by simpa [ComplexFunctions.sec] using inv_ne_zero hx, 1, by norm_num⟩⟩
  · norm_num [integralOuterSecSample, ComplexFunctions.sec]

theorem rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex.head! integralOuterSecSample 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingIntegralOuterOrder, rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts]
  · norm_num [integralOuterSecSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · norm_num [integralOuterSecSample]
    have hn : ∀ᶠ x : ℂ in 𝓝 0, Complex.cos x ≠ 0 :=
      Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    exact ⟨hn, hn.mono fun _ hx => Or.inr ⟨by simpa [ComplexFunctions.sec] using inv_ne_zero hx, 1, by norm_num⟩⟩
  · norm_num [integralOuterSecSample, ComplexFunctions.sec]

end OSR.Rubi
