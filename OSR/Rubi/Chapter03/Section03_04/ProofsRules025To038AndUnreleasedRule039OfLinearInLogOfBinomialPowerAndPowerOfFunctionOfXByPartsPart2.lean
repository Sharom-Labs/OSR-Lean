module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules001To038AndUnreleasedRule039
public import OSR.Rubi.Chapter03.Section03_04.StatedRules006To027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_04.ProofsRules025To038AndUnreleasedRule039OfLinearInLogOfBinomialPowerAndPowerOfFunctionOfXByParts
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.NonzeroLinears

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_implied (cs' := .ne (.var "n") (.int 0) :: rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.conditions)
      (fun env h => List.forall_mem_cons.2 ⟨by
        have h1 := h (.gt (.var "n") (.int 1)) (by simp [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts])
        simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Int.cast_one, Int.cast_zero, true_and] at h1 ⊢
        exact (complex_linear_ne_zero_of_one_lt_or_lt_neg_one.1 _ h1).1, h⟩)
      (branchCutsAreThin_of_moves (by decide)))
    fun E _ => rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.heads rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_implied (cs' := .ne (.var "n") (.int 0) :: rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.conditions)
      (fun env h => List.forall_mem_cons.2 ⟨by
        have h1 := h (.gt (.var "n") (.int 1)) (by simp [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts])
        simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Int.cast_one, Int.cast_zero, true_and] at h1 ⊢
        exact (complex_linear_ne_zero_of_one_lt_or_lt_neg_one.1 _ h1).1, h⟩)
      (branchCutsAreThin_of_moves (by decide)))
    fun E _ => rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
