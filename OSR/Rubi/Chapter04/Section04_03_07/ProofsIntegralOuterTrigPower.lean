module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedOffCutFactor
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
def rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder : CalculusRule :=
  { rubi04_03_07Rule003FunctionTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))]
    offCutComplex := [] }

noncomputable def rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder.heads rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder] at hc
  obtain ⟨hp, dk, j, hj⟩ := hc
  have h1 : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have near := hN.mono fun x hF => by
    slope_values [rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder] at hF
    slope_values [rubi04_03_07Rule003FunctionTimesTanPowerRewritingAwayFromBranchCuts] at hF
    have key := L.integral_product_power_factor (a := env "b") hp ⟨j, hj⟩ hF.2.1.2 h1 h1
      (by simpa only [pow_one_zero L, mul_one] using hF.2.2)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hF key
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder]
  slope_values [rubi04_03_07Rule003FunctionTimesTanPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, ha, du, dv, _, _, h0, pv, _, _, hratio, hprod⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "b") (env "p"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralOuterTanSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else 1

theorem rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder_instance :
    IntegralCutPointInstance rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder rubi04_03_07Rule003FunctionTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex.head! integralOuterTanSample 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_03_07Rule003FunctionTimesTanPowerRewritingIntegralOuterOrder, rubi04_03_07Rule003FunctionTimesTanPowerRewritingAwayFromBranchCuts]
  · norm_num [integralOuterTanSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · norm_num [integralOuterTanSample]
    have hc0 : Complex.cos ((Real.pi : ℂ) / 4) ≠ 0 := by
      rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos]
      simp [Real.cos_pi_div_four]
    have hs0 : Complex.sin ((Real.pi : ℂ) / 4) ≠ 0 := by
      rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
      simp [Real.sin_pi_div_four]
    have hc : ∀ᶠ x : ℂ in 𝓝 0, Complex.cos ((Real.pi : ℂ) / 4 + x) ≠ 0 :=
      (Complex.continuous_cos.continuousAt.comp (continuousAt_id.const_add _)).eventually_ne (by simpa using hc0)
    have hs : ∀ᶠ x : ℂ in 𝓝 0, Complex.sin ((Real.pi : ℂ) / 4 + x) ≠ 0 :=
      (Complex.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)).eventually_ne (by simpa using hs0)
    exact ⟨hc, (hs.and hc).mono fun _ ⟨hs, hc⟩ => Or.inr ⟨div_ne_zero hs hc, 1, by norm_num⟩⟩
  · have ht : Complex.tan ((Real.pi : ℂ) / 4) = 1 := by
      rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_tan]
      simp [Real.tan_pi_div_four]
    norm_num [integralOuterTanSample, ht]

end OSR.Rubi
