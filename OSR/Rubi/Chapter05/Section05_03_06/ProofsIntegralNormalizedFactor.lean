module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralNormalizedFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Normalization at integral power orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The normalized base need not lie on the slit plane at integral order. -/
def rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting with
    id := "integration.rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "p"),
    .ne (.var "c") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder.heads rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder.heads, rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder] at hc
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder] at hF
    slope_values [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting] at hF
    have hc0 := hc.2
    have hx0 := hF.1.2.1
    have eq : env "c" + env "d" * x⁻¹ = env "c" * (1 + env "d" * (env "c" * x)⁻¹) := by
      field_simp
    obtain ⟨hz, h0, hratio, hprod⟩ := L.integral_normalized_ratio hc.1 hF.1.2.2 eq
    exact And.intro hF (And.intro hz (And.intro h0 (And.intro hratio hprod)))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder]
  slope_values [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting]
  obtain ⟨hF, hz, h0, hratio, hprod⟩ := pointwise.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hc.2 (by tauto)
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "c") (env "p"))).congr_of_eventuallyEq
      (pointwise.mono fun _ h => h.2.2.2.1)
  · rw [hratio]
    rw [← hprod]
    ring

/-- The normalized base need not lie on the slit plane at integral order. -/
def rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting with
    id := "integration.rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "p"),
    .ne (.var "c") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder.heads rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder.heads, rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder] at hc
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder] at hF
    slope_values [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting] at hF
    have hc0 := hc.2
    have hx0 := hF.1.1
    have eq : env "c" + env "d" * x⁻¹ = env "c" * (1 + env "d" * (env "c" * x)⁻¹) := by
      field_simp
    obtain ⟨hz, h0, hratio, hprod⟩ := L.integral_normalized_ratio hc.1 hF.1.2 eq
    exact And.intro hF (And.intro hz (And.intro h0 (And.intro hratio hprod)))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder]
  slope_values [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting]
  obtain ⟨hF, hz, h0, hratio, hprod⟩ := pointwise.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hc.2 (by tauto)
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "c") (env "p"))).congr_of_eventuallyEq
      (pointwise.mono fun _ h => h.2.2.2.1)
  · rw [hratio]
    rw [← hprod]
    ring

def integralNormalizedArccotSample (s : String) : ℂ := if s = "d" then -2 else 1

theorem rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.offCutComplex.head! integralNormalizedArccotSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder, rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting]
  · norm_num [integralNormalizedArccotSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · norm_num [integralNormalizedArccotSample, -Filter.eventually_and]
    have hi : ContinuousAt (fun x : ℂ => x⁻¹) 1 := continuousAt_id.inv₀ (by norm_num)
    have hb : ContinuousAt (fun x : ℂ => 1 + -(2 * x⁻¹)) 1 :=
      continuousAt_const.add (hi.const_mul 2).neg
    have ha : ContinuousAt (fun x : ℂ => 1 + (x⁻¹)^2) 1 := continuousAt_const.add (hi.pow 2)
    have hz : ∀ᶠ x : ℂ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne (by norm_num)
    have hs := ha.eventually (Complex.isOpen_slitPlane.mem_nhds (show (1 + ((1 : ℂ)⁻¹)^2) ∈ Complex.slitPlane by
      norm_num [Complex.mem_slitPlane_iff]))
    have hbin := hb.eventually_ne (by norm_num : (1 : ℂ) + -(2 * (1 : ℂ)⁻¹) ≠ 0)
    refine ⟨⟨hz.mono fun x hx => Or.inl hx, hbin.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩,
      hz.mono (fun x hx => Or.inl hx), ?_⟩
    simpa [Complex.mem_slitPlane_iff, inv_pow, Complex.inv_re, Complex.inv_im] using hs
  · norm_num [integralNormalizedArccotSample]

theorem rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.offCutComplex.head! integralNormalizedArccotSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewritingIntegralNormalizedOrder, rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting]
  · norm_num [integralNormalizedArccotSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · norm_num [integralNormalizedArccotSample, -Filter.eventually_and]
    have hi : ContinuousAt (fun x : ℂ => x⁻¹) 1 := continuousAt_id.inv₀ (by norm_num)
    have hb : ContinuousAt (fun x : ℂ => 1 + -(2 * x⁻¹)) 1 :=
      continuousAt_const.add (hi.const_mul 2).neg
    have ha : ContinuousAt (fun x : ℂ => 1 + (x⁻¹)^2) 1 := continuousAt_const.add (hi.pow 2)
    have hz : ∀ᶠ x : ℂ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne (by norm_num)
    have hs := ha.eventually (Complex.isOpen_slitPlane.mem_nhds (show (1 + ((1 : ℂ)⁻¹)^2) ∈ Complex.slitPlane by
      norm_num [Complex.mem_slitPlane_iff]))
    have hbin := hb.eventually_ne (by norm_num : (1 : ℂ) + -(2 * (1 : ℂ)⁻¹) ≠ 0)
    refine ⟨⟨hz.mono fun x hx => Or.inl hx, hbin.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩,
      hz.mono (fun x hx => Or.inl hx), ?_⟩
    simpa [Complex.mem_slitPlane_iff, inv_pow, Complex.inv_re, Complex.inv_im] using hs
  · norm_num [integralNormalizedArccotSample]

end OSR.Rubi
