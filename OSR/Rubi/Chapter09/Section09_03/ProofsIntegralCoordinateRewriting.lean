module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.ProofsRules044To065ByRewriting
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Rewritings with the coordinate cut removed at integral order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
set_option linter.unusedSimpArgs false

/-- The coordinate cut is unnecessary at an integral order of the new coordinate power. -/
def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower : CalculusRule :=
  { rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts with
    id := "integration.rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "m") (.var "p")) :: rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts.conditions
    offCutComplex := [] }

noncomputable def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower.heads : List HeadSemantics := rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads

theorem rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower.heads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower.heads, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hF := hF.self_of_nhds
  simp only [rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting] at hc hF ⊢
  read_powers at hc hF ⊢
  obtain ⟨hi, h1, h2, h3, h4⟩ := hc
  obtain ⟨⟨dm, hp⟩, dn, hq⟩ := hF
  have t0 := L.pow.ne_zero _ _ dm
  have dX : (PowerExtension.complexWithHeads E).powDefined t (env "m" * env "p") := .inr ⟨t0, hi⟩
  have X0 := L.alg.ne_zero _ _ dX
  refine ⟨dX, ⟨⟨⟨dm, hp⟩, dn, hq⟩, dX, X0⟩, Section09_03.hasDerivAt_opposite_binomial_powers_zero L (X := fun v => v) h1 h2 h3 h4
    ((HasLogarithmicDerivativeAt.of_deriv (hasDerivAt_id' t) (L.pow.ne_zero _ _ dm)).congr_logarithmic_derivative (one_mul _)) dX dm dn hp hq, ?_⟩
  field_simp

noncomputable def coordinateRewritingEnv09_03 (s : String) : ℂ := if s = "b" then 2 else if s = "c" then -2 else if s = "d" || s = "n" || s = "q" then -1 else 1

theorem rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts.offCutComplex.head! coordinateRewritingEnv09_03 (-1) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals simp only [rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting]
  all_goals integral_cut_point_values [rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingIntegralXPower, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts]
  all_goals norm_num [rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ConditionHoldsWithPowers, Function.update, coordinateRewritingEnv09_03, Complex.cpow_natCast, Complex.cpow_intCast, intValue?_eq_some_iff]
  all_goals
    repeat' apply And.intro
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · right
    refine ⟨?_, -1, by norm_num⟩
    rw [Complex.cpow_neg, Complex.cpow_one]
    norm_num

end OSR.Rubi
