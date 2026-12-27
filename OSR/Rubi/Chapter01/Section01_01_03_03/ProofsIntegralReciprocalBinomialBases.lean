module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.IntegralReciprocalBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Reciprocal binomial powers without branch cuts at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology


/-- At integral `q`, the normalization factor is `1` even on the old cuts. -/
def rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder : CalculusRule :=
  { rubi01_01_03_03Rule073TwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder"
    conditions := [.int (.var "q"), .int (.fn "k" (.args [(.var "q")])),
      .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))]
    offCutComplex := [] }

noncomputable def rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder.heads : List HeadSemantics := rubi01_01_03_03Rule073TwoBinomialPowersRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder.heads rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder.heads, rubi01_01_03_03Rule073TwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder] at hc
  have hmn := hc.2.2
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder] at hF
    slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting] at hF
    have hq := hc.1
    have hk := hc.2.1.1
    have hK := hc.2.1.2
    rw [hmn] at hF
    obtain ⟨hn, hnq, hns, hus, hvs, hvq, he, hval⟩ :=
      integral_reciprocal_binomial L hF.2.1 hF.2.2 hq hK
    have hiq := (PowerEquals.self hnq).ne_zero L
    have his := (PowerEquals.self hvs).ne_zero L
    exact And.intro hk (And.intro hF (And.intro hn (And.intro hnq
      (And.intro hns (And.intro hus (And.intro hvs (And.intro hvq
        (And.intro hiq (And.intro his (And.intro he hval))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder]
  slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting]
  obtain ⟨hk, hF, hn, hnq, hns, hus, hvs, hvq, hiq, his, he, hval⟩ := pointwise.self_of_nhds
  rw [hmn]
  refine ⟨⟨⟨hF.1, hn, hvq⟩, hnq, hiq⟩, ⟨⟨⟨⟨hk, hns⟩, hF.2.1, hk, hus⟩, ⟨hn, hk, hvs⟩, his⟩, ?_, ?_⟩⟩
  · refine (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [pointwise] with _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  · rw [he, one_mul]
    rw [mul_assoc, hval]

theorem rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder_instance :
    IntegralCutPointInstance rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder rubi01_01_03_03Rule073TwoBinomialPowersRewriting.offCutComplex[1]! integralReciprocalBinomialSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralBinomialOrder, rubi01_01_03_03Rule073TwoBinomialPowersRewriting]
  all_goals norm_num [integralReciprocalBinomialSample, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

/-- At integral `q`, the normalization factor is `1` even on the old cuts. -/
def rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder : CalculusRule :=
  { rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder"
    conditions := [.int (.var "q"), .int (.fn "k" (.args [(.var "q")])),
      .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))]
    offCutComplex := [] }

noncomputable def rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder.heads : List HeadSemantics := rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder.heads rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder.heads, rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder] at hc
  have hmn := hc.2.2
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder] at hF
    slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting] at hF
    have hq := hc.1
    have hk := hc.2.1.1
    have hK := hc.2.1.2
    rw [hmn] at hF
    obtain ⟨hn, hnq, hns, hus, hvs, hvq, he, hval⟩ :=
      integral_reciprocal_binomial L hF.2.1 hF.2.2 hq hK
    have hiq := (PowerEquals.self hnq).ne_zero L
    have his := (PowerEquals.self hvs).ne_zero L
    exact And.intro hk (And.intro hF (And.intro hn (And.intro hnq
      (And.intro hns (And.intro hus (And.intro hvs (And.intro hvq
        (And.intro hiq (And.intro his (And.intro he hval))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder]
  slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting]
  obtain ⟨hk, hF, hn, hnq, hns, hus, hvs, hvq, hiq, his, he, hval⟩ := pointwise.self_of_nhds
  rw [hmn]
  refine ⟨⟨⟨hF.1, hn, hvq⟩, hnq, hiq⟩, ⟨⟨⟨⟨hk, hns⟩, hF.2.1, hk, hus⟩, ⟨hn, hk, hvs⟩, his⟩, ?_, ?_⟩⟩
  · refine (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [pointwise] with _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  · rw [he, one_mul]
    rw [mul_assoc, hval]

theorem rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder_instance :
    IntegralCutPointInstance rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.offCutComplex[1]! integralReciprocalBinomialSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingIntegralBinomialOrder, rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting]
  all_goals norm_num [integralReciprocalBinomialSample, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
