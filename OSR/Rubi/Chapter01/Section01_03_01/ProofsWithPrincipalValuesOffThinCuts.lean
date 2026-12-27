module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.ProofsCardanoFactorsOffBranchCuts
import OSR.FractionalPower.PrincipalValues.VaryingCuts

@[expose] public section

/-!
# Rules of section 1.3.1 with principal values, off cuts that depend on roots of constants

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated_of_varying`).  The expressions on whose cuts the rule says nothing are polynomials in
the variable with a coefficient that is not 0, so the cuts are thin.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts_holds_complex :
    rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_of_varying ["p"] [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts_holds_off_all_cuts (by decide) (by decide) (fun E env hc => by
    have h := ne_zero_of_conditionHoldsWithPrincipalValues hc "d" (by decide)
    exact List.forall_mem_cons.2 ⟨variesNear_linear rfl rfl h, List.forall_mem_cons.2
      ⟨variesNear_quadratic_expression rfl rfl rfl (by simpa only [evalWithPowers, eval_int_two_pow] using pow_ne_zero 2 h), nofun⟩⟩) (.inl rfl)

theorem rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts_holds_complex :
    rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_of_varying ["p"] [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts_holds_off_all_cuts (by decide) (by decide) (fun E env hc => by
    have h := ne_zero_of_conditionHoldsWithPrincipalValues hc "d" (by decide)
    exact List.forall_mem_cons.2 ⟨variesNear_linear rfl rfl h, List.forall_mem_cons.2
      ⟨variesNear_quadratic_expression rfl rfl rfl (by simpa only [evalWithPowers, eval_int_two_pow] using pow_ne_zero 2 h), nofun⟩⟩) (.inl rfl)

theorem rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts_holds_complex :
    rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_of_varying ["p"] [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts_holds_off_all_cuts (by decide) (by decide) (fun E env hc => by
    have h := ne_zero_of_conditionHoldsWithPrincipalValues hc "d" (by decide)
    exact List.forall_mem_cons.2 ⟨variesNear_linear rfl rfl h, List.forall_mem_cons.2
      ⟨variesNear_quadratic_expression rfl rfl rfl (by simpa only [evalWithPowers, eval_int_two_pow] using pow_ne_zero 2 h), nofun⟩⟩) (.inl rfl)

theorem rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts_holds_complex :
    rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_of_varying ["p"] [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts_holds_off_all_cuts (by decide) (by decide) (fun E env hc => by
    have h := ne_zero_of_conditionHoldsWithPrincipalValues hc "d" (by decide)
    exact List.forall_mem_cons.2 ⟨variesNear_linear rfl rfl h, List.forall_mem_cons.2
      ⟨variesNear_quadratic_expression rfl rfl rfl (by simpa only [evalWithPowers, eval_int_two_pow] using pow_ne_zero 2 h), nofun⟩⟩) (.inl rfl)

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts_holds_complex :
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_of_varying ["m", "p"] [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts_holds_off_all_cuts (by decide) (by decide) (fun E env hc => by
    have h := ne_zero_of_conditionHoldsWithPrincipalValues hc "d" (by decide)
    exact List.forall_mem_cons.2 ⟨variesNear_linear rfl rfl h, List.forall_mem_cons.2
      ⟨variesNear_quadratic_expression rfl rfl rfl (by simpa only [evalWithPowers, eval_int_two_pow] using pow_ne_zero 2 h), nofun⟩⟩) (.inl rfl)

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts_holds_complex :
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_of_varying ["m", "p"] [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts_holds_off_all_cuts (by decide) (by decide) (fun E env hc => by
    have h := ne_zero_of_conditionHoldsWithPrincipalValues hc "d" (by decide)
    exact List.forall_mem_cons.2 ⟨variesNear_linear rfl rfl h, List.forall_mem_cons.2
      ⟨variesNear_quadratic_expression rfl rfl rfl (by simpa only [evalWithPowers, eval_int_two_pow] using pow_ne_zero 2 h), nofun⟩⟩) (.inl rfl)

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts_holds_complex :
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_of_varying ["m", "p"] [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts_holds_off_all_cuts (by decide) (by decide) (fun E env hc => by
    have h := ne_zero_of_conditionHoldsWithPrincipalValues hc "d" (by decide)
    exact List.forall_mem_cons.2 ⟨variesNear_linear rfl rfl h, List.forall_mem_cons.2
      ⟨variesNear_quadratic_expression rfl rfl rfl (by simpa only [evalWithPowers, eval_int_two_pow] using pow_ne_zero 2 h), nofun⟩⟩) (.inl rfl)

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts_holds_complex :
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated_of_varying ["m", "p"] [("a", [([], 6)]), ("b", [([], 6)]), ("d", [([], 6)])]
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts_holds_off_all_cuts (by decide) (by decide) (fun E env hc => by
    have h := ne_zero_of_conditionHoldsWithPrincipalValues hc "d" (by decide)
    exact List.forall_mem_cons.2 ⟨variesNear_linear rfl rfl h, List.forall_mem_cons.2
      ⟨variesNear_quadratic_expression rfl rfl rfl (by simpa only [evalWithPowers, eval_int_two_pow] using pow_ne_zero 2 h), nofun⟩⟩) (.inl rfl)

end OSR.Rubi
