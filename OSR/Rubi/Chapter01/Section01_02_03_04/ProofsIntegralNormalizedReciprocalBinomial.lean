module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralScaledReciprocalBinomial
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of reciprocal-normalized binomials -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The reciprocal normalization preserves the power domain at integral order. -/
def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder : CalculusRule :=
  { rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder"
    conditions := [.int (.var "q"), .int (.fn "k" (.args [(.var "q")])), .ne (.var "e") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads : List HeadSemantics := rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder] at hc
  obtain ⟨ho, ⟨hk, hK⟩, he⟩ := hc
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder] at hF
    slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hF
    obtain ⟨⟨hm, ⟨hr, hu⟩⟩, hG⟩ := hF
    obtain ⟨heK, hn, hX, hS, huS, hvS, hvQ, hC, hval⟩ :=
      integral_scaled_reciprocal_binomial L hr he hu ho hK
    have hnS := (PowerEquals.self hvS).ne_zero L
    obtain ⟨hY, hYv⟩ := L.alg.add _ _ _ hm hX
    exact And.intro hm (And.intro hY (And.intro hYv (And.intro hr (And.intro hG (And.intro heK
      (And.intro hn (And.intro hS (And.intro huS (And.intro hvS (And.intro hvQ (And.intro hnS (And.intro hC (hval)))))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder]
  slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting]
  obtain ⟨hm, hY, hYv, hr, hG, heK, hn, hS, huS, hvS, hvQ, hnS, hC, hval⟩ := pointwise.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · refine (hasDerivAt_const t ((PowerExtension.complexWithHeads E).pow (env "e") (env "q"))).congr_of_eventuallyEq ?_
    filter_upwards [pointwise] with _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC, _⟩
    exact hC
  · rw [hC, hYv]
    rw [← hval]
    ring

def normalizedReciprocalWeightedBinomialsSample (s : String) : ℂ := if s = "d" then -2 else 1

theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder_instance :
    IntegralCutPointInstance rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.offCutComplex[1]! normalizedReciprocalWeightedBinomialsSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting]
  all_goals norm_num [normalizedReciprocalWeightedBinomialsSample, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
