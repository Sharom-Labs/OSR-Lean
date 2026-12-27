module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralScaledReciprocalBinomial
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of reciprocal-normalized binomials -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The reciprocal normalization preserves the power domain at integral order. -/
def rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder : CalculusRule :=
  { rubi01_02_03_03Rule052TwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder"
    conditions := [.int (.var "q"), .int (.fn "k" (.args [(.var "q")])), .ne (.var "e") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads : List HeadSemantics := rubi01_02_03_03Rule052TwoBinomialPowersRewriting.heads

theorem rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder.heads, rubi01_02_03_03Rule052TwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder] at hc
  obtain ⟨ho, ⟨hk, hK⟩, he⟩ := hc
  have pointwise := hN.mono fun x hF => by
    slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder] at hF
    slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting] at hF
    obtain ⟨⟨hr, hu⟩, hG⟩ := hF
    obtain ⟨heK, hn, hX, hS, huS, hvS, hvQ, hC, hval⟩ :=
      integral_scaled_reciprocal_binomial L hr he hu ho hK
    have hnS := (PowerEquals.self hvS).ne_zero L
    exact And.intro hX (And.intro hr (And.intro hG (And.intro heK (And.intro hn (And.intro hS
      (And.intro huS (And.intro hvS (And.intro hvQ (And.intro hnS (And.intro hC (hval)))))))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder]
  slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting]
  obtain ⟨hX, hr, hG, heK, hn, hS, huS, hvS, hvQ, hnS, hC, hval⟩ := pointwise.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · refine (hasDerivAt_const t ((PowerExtension.complexWithHeads E).pow (env "e") (env "q"))).congr_of_eventuallyEq ?_
    filter_upwards [pointwise] with _ ⟨_, _, _, _, _, _, _, _, _, _, hC, _⟩
    exact hC
  · rw [hC]
    rw [← hval]
    ring

def normalizedReciprocalBinomialsSample (s : String) : ℂ := if s = "d" then -2 else 1

theorem rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder_instance :
    IntegralCutPointInstance rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder rubi01_02_03_03Rule052TwoBinomialPowersRewriting.offCutComplex[1]! normalizedReciprocalBinomialsSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_03Rule052TwoBinomialPowersRewritingIntegralNormalizedReciprocalOrder, rubi01_02_03_03Rule052TwoBinomialPowersRewriting]
  all_goals norm_num [normalizedReciprocalBinomialsSample, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
