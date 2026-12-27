module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.IntegralNormalizedFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Normalization at integral power orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The normalized base need not lie on the slit plane at integral order. -/
def rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting with
    id := "integration.rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "p"), .ne (.var "a") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder.heads rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F", "G"] ["e", "h"] (by decide) <| by
  refine ⟨by simp [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder.heads, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder] at hc
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder] at hF
    slope_values [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting] at hF
    have hc0 := hc.2
    have eq : env "a" + env "b" * (P.pow (env "F") (env "e" * (env "c" + env "d" * x))) =
        env "a" * (1 + env "b" * (env "a")⁻¹ * (P.pow (env "F") (env "e" * (env "c" + env "d" * x)))) := by
      field_simp
    obtain ⟨hz, h0, hratio, hprod⟩ := L.integral_normalized_ratio hc.1 hF.2.2 eq
    exact And.intro hF (And.intro hz (And.intro h0 (And.intro hratio hprod)))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder]
  slope_values [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting]
  obtain ⟨hF, hz, h0, hratio, hprod⟩ := pointwise.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "a") (env "p"))).congr_of_eventuallyEq
      (pointwise.mono fun _ h => h.2.2.2.1)
  · rw [hratio]
    rw [← hprod]
    ring

def integralNormalizedExpSample (s : String) : ℂ := if s = "b" then -1 else if s = "F" || s = "G" then 2 else if s = "c" || s = "f" then 0 else 1

theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.offCutComplex.head! integralNormalizedExpSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingIntegralNormalizedOrder, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting]
  · norm_num [integralNormalizedExpSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · norm_num [integralNormalizedExpSample, -Filter.eventually_and]
    have hc : ContinuousAt (fun x : ℂ => 1 + -(2 : ℂ) ^ x) 1 := by
      have hd : Continuous (fun x : ℂ => (2 : ℂ) ^ x) := by
        simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
        fun_prop
      exact continuousAt_const.add hd.continuousAt.neg
    filter_upwards [hc.eventually_ne (by norm_num : (1 : ℂ) + -(2 : ℂ) ^ (1 : ℂ) ≠ 0)] with x hx
    exact Or.inr ⟨hx, 1, by norm_num⟩
  · norm_num [integralNormalizedExpSample]

end OSR.Rubi
