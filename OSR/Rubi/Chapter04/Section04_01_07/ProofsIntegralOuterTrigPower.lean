module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutFactor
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
def rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_01_07Rule040FunctionTimesSinPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))]
    offCutComplex := [] }

noncomputable def rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder.heads rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_01_07Rule040FunctionTimesSinPowerRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "b") hp ⟨j, hj⟩ hF.2.1 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.2.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder]
  slope_values [rubi04_01_07Rule040FunctionTimesSinPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "b") (env "p"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralOuterSinSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "e" then (Real.pi : ℂ) / 2 else 1

theorem rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder rubi04_01_07Rule040FunctionTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex.head! integralOuterSinSample 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_01_07Rule040FunctionTimesSinPowerRewritingIntegralOuterOrder, rubi04_01_07Rule040FunctionTimesSinPowerRewritingAwayFromBranchCuts]
  · norm_num [integralOuterSinSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · norm_num [integralOuterSinSample]
    have hn : ∀ᶠ x : ℂ in 𝓝 0, Complex.sin ((Real.pi : ℂ) / 2 + x) ≠ 0 :=
      (Complex.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)).eventually_ne (by simp [Complex.sin_pi_div_two])
    exact hn.mono fun _ hx => Or.inr ⟨hx, 1, by norm_num⟩
  · norm_num [integralOuterSinSample, Complex.sin_pi_div_two]

end OSR.Rubi
