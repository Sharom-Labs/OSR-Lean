module

public import OSR.Rubi.Chapter03.Section03_01_05.ProofsTwoLogarithmPowerOrders
import OSR.Rubi.Chapter03.StationaryLogarithmCuts

@[expose] public section

/-! # The stationary scale in the two-logarithm charts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample (scale : String) (s : String) : ℂ :=
  if s = scale then -1 else if s = "n" ∨ s = "r" ∨ s = "b" ∨ s = "e" then 0 else 1

private theorem sample_argument_not_slit (E : HeadInterpretation ℂ) {scale order : String}
    (hs : scale ≠ "x") (ho : order ≠ "x") (hz : sample scale order = 0) (v : ℂ) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update (sample scale) "x" v) (twoLogPowerArgument scale order) ∉ Complex.slitPlane := by
  simp only [twoLogPowerArgument, evalWithPowers, Function.update_of_ne hs, Function.update_of_ne ho,
    PowerExtension.complexWithHeads, hz, Complex.cpow_zero, mul_one]
  norm_num [sample, Complex.slitPlane]

/-- The `Log[f x^r]` cut excludes every point for `f = -1` and `r = 0`. -/
theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower_not_holds_complex :
    ¬ rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.HoldsForAllExponentsWithHeads rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.heads by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample "f") 1
    (z := twoLogPowerArgument "f" "r") (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, twoLogPowerChart, twoLogPowerConstant, twoLogPowerCoefficient,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads]
  · stationary_weight_domain with sample [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction]
  · exact sample_argument_not_slit E (by decide) (by decide) (by simp [sample])

/-- The `Log[c x^n]` cut excludes every point for `c = -1` and `n = 0`. -/
theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower_not_holds_complex :
    ¬ rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.HoldsForAllExponentsWithHeads rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.heads by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample "c") 1
    (z := twoLogPowerArgument "c" "n") (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, twoLogPowerChart, twoLogPowerConstant, twoLogPowerCoefficient,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads]
  · stationary_weight_domain with sample [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction]
  · exact sample_argument_not_slit E (by decide) (by decide) (by simp [sample])

/-- The `Log[c x^n]` cut excludes every point for `c = -1` and `n = 0`. -/
theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders_not_holds_complex :
    ¬ rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample "c") 1
    (z := twoLogPowerArgument "c" "n") (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders] at hm
    rcases hm with rfl | rfl
    all_goals norm_num [sample, twoLogPowerChart, twoLogPowerConstant, twoLogPowerCoefficient,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads]
  · stationary_weight_domain with sample [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction]
  · exact sample_argument_not_slit E (by decide) (by decide) (by simp [sample])

end OSR.Rubi
