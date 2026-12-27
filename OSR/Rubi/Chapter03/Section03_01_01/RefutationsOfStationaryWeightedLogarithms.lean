module

public import OSR.Rubi.Chapter03.Section03_01_01.ProofsLogarithmPowerOrders
import OSR.Rubi.Chapter03.StationaryLogarithmCuts

@[expose] public section

/-! # Stationary logarithms in weighted rules

A negative constant logarithm still has a value, but an explicit cut for its
stationary argument would remove the entire neighborhood of a defined source.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample (m a e : ℂ) (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" ∨ s = "b" then 0
  else if s = "m" then m else if s = "a" then a else if s = "e" then e else 1

/-- The explicit cut excludes every point when `c = -1` and `n = 0`. -/
theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut_not_holds_complex :
    ¬ rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.HoldsForAllExponentsWithHeads rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads by simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads, AllHeadsHaveMeaning])
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE (sample 1 1 0) 1
    (z := monomialLogArgument) (by simp [logPowerArgument, monomialLogArgument, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, logPowerChart]) (by decide) ?_ ?_ ?_
  · intro cond hm
    simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, logPowerChart] at hm
    obtain rfl := hm
    all_goals norm_num [*, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · monomial_parts_domain with sample near 1 [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, logPowerChart]
  · exact monomialLogArgument_not_slit_at_zero_order (sample 1 1 0) (by simp [sample])
      (by norm_num [sample, Complex.slitPlane])

end OSR.Rubi
