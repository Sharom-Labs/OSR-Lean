module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralReciprocalBinomial
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of reciprocal-normalized binomials -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The reciprocal normalization preserves the power domain at integral order. -/
def rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder : CalculusRule :=
  { rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [(.var "p")])),
      .eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n"))]
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads : List HeadSemantics := rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads, rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder] at hc
  obtain ⟨ho, ⟨hk, hK⟩, he⟩ := hc
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder] at hF
    slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting] at hF
    rw [he] at hF
    obtain ⟨⟨hm, hB⟩, hr, hu⟩ := hF
    have hform : (-2 : ℂ) * env "n" = -1 * (2 * env "n") := by ring
    rw [hform] at hr hu
    obtain ⟨hn, hnq, hns, hus, hvs, hvq, hC, hval⟩ := integral_reciprocal_binomial L hr hu ho hK
    have hflip := ((PowerEquals.self hnq).zpow L (-1)).congr
      (b := (-1 * 2 * env "n") * env "p") (by push_cast; ring)
    obtain ⟨hy, hyv⟩ := L.alg.add _ _ _ hm hflip.1
    have hvs0 := (PowerEquals.self hvs).ne_zero L
    exact And.intro hm (And.intro hB (And.intro hr (And.intro hn (And.intro hns (And.intro hus
      (And.intro hvs (And.intro hvq (And.intro hy (And.intro hyv (And.intro hflip.2 (And.intro hvs0 (And.intro hC (hval)))))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder]
  slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting]
  obtain ⟨hm, hB, hr, hn, hns, hus, hvs, hvq, hy, hyv, hflip, hvs0, hC, hval⟩ := pointwise.self_of_nhds
  have harg : (-2 : ℂ) * env "n" = -1 * (2 * env "n") := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · rw [harg]
    tauto
  · refine (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [pointwise] with _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC, _⟩
    rwa [harg]
  · rw [he, harg, hC, one_mul, hyv, hflip, zpow_neg_one]
    rw [← hval]
    ring

def normalizedReciprocalTrinomialSample (s : String) : ℂ := if s = "a" then -2 else if s = "mn2" then -2 else 1

theorem rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder_instance :
    IntegralCutPointInstance rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.offCutComplex[1]! normalizedReciprocalTrinomialSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder, rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting]
  all_goals norm_num [normalizedReciprocalTrinomialSample, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
