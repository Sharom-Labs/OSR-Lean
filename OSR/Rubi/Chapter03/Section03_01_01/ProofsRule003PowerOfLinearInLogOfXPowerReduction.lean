module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_01.StatedRules001To006
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_01_01.ProofsRules001To003OfPowerOfLinearInLogOfXPowerByReduction
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.NonzeroLinears

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.conditions
      rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.body rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.result
      rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.integrals := fun env h =>
  rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws I P K lc ord env (by
    simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.heads rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.heads rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (LogDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

end OSR.Rubi
