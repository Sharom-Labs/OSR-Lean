module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.IntegralReciprocalBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Reciprocal binomial powers without branch cuts at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology


/-- At integral `q`, the normalization factor is `1` even on the old cuts. -/
def rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder : CalculusRule :=
  { rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder"
    conditions := [.int (.var "q"), .int (.fn "k" (.args [(.var "q")])),
      .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))]
    offCutComplex := [] }

noncomputable def rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder.heads : List HeadSemantics := rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder.heads rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder.heads, rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder] at hc
  have hmn := hc.2.2
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder] at hF
    slope_values [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting] at hF
    have hq := hc.1
    have hk := hc.2.1.1
    have hK := hc.2.1.2
    rw [hmn] at hF
    obtain ⟨hn, hnq, hns, hus, hvs, hvq, he, hval⟩ :=
      integral_reciprocal_binomial L hF.2.1 hF.2.2 hq hK
    have hiq := (PowerEquals.self hnq).ne_zero L
    have his := (PowerEquals.self hvs).ne_zero L
    have hs := ((PowerEquals.self hF.1.1).add L ((PowerEquals.self hnq).zpow L (-1))).congr
      (b := env "m" + (-1 * env "n") * env "q") (by push_cast; ring)
    simp only [zpow_neg_one] at hs
    exact And.intro hk (And.intro hF (And.intro hn (And.intro hnq
      (And.intro hns (And.intro hus (And.intro hvs (And.intro hvq
        (And.intro hiq (And.intro his (And.intro he (And.intro hval hs)))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder]
  slope_values [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting]
  obtain ⟨hk, hF, hn, hnq, hns, hus, hvs, hvq, hiq, his, he, hval, hs⟩ := pointwise.self_of_nhds
  rw [hmn]
  refine ⟨⟨⟨hs.1, hF.1.2⟩, hn, hvq⟩, ⟨⟨⟨⟨hk, hns⟩, hF.2.1, hk, hus⟩, ⟨hn, hk, hvs⟩, his⟩, ?_, ?_⟩⟩
  · refine (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [pointwise] with _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  · rw [he, one_mul, hs.2]
    rw [← hval]
    ring

theorem rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder_instance :
    IntegralCutPointInstance rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting.offCutComplex[1]! integralReciprocalBinomialSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder, rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting]
  all_goals norm_num [integralReciprocalBinomialSample, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

/-- At integral `q`, the normalization factor is `1` even on the old cuts. -/
def rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder : CalculusRule :=
  { rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder"
    conditions := [.int (.var "q"), .int (.fn "k" (.args [(.var "q")])),
      .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))]
    offCutComplex := [] }

noncomputable def rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder.heads : List HeadSemantics := rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder.heads rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder.heads, rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder] at hc
  have hmn := hc.2.2
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder] at hF
    slope_values [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting] at hF
    have hq := hc.1
    have hk := hc.2.1.1
    have hK := hc.2.1.2
    rw [hmn] at hF
    obtain ⟨hn, hnq, hns, hus, hvs, hvq, he, hval⟩ :=
      integral_reciprocal_binomial L hF.2.1 hF.2.2 hq hK
    have hiq := (PowerEquals.self hnq).ne_zero L
    have his := (PowerEquals.self hvs).ne_zero L
    have hs := ((PowerEquals.self hF.1.1).add L ((PowerEquals.self hnq).zpow L (-1))).congr
      (b := env "m" + (-1 * env "n") * env "q") (by push_cast; ring)
    simp only [zpow_neg_one] at hs
    exact And.intro hk (And.intro hF (And.intro hn (And.intro hnq
      (And.intro hns (And.intro hus (And.intro hvs (And.intro hvq
        (And.intro hiq (And.intro his (And.intro he (And.intro hval hs)))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder]
  slope_values [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting]
  obtain ⟨hk, hF, hn, hnq, hns, hus, hvs, hvq, hiq, his, he, hval, hs⟩ := pointwise.self_of_nhds
  rw [hmn]
  refine ⟨⟨⟨hs.1, hF.1.2⟩, hn, hvq⟩, ⟨⟨⟨⟨hk, hns⟩, hF.2.1, hk, hus⟩, ⟨hn, hk, hvs⟩, his⟩, ?_, ?_⟩⟩
  · refine (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [pointwise] with _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  · rw [he, one_mul, hs.2]
    rw [← hval]
    ring

theorem rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder_instance :
    IntegralCutPointInstance rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting.offCutComplex[1]! integralReciprocalBinomialSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralBinomialOrder, rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting]
  all_goals norm_num [integralReciprocalBinomialSample, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
