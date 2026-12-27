module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules032To041
import OSR.FractionalPower.PrincipalValues.VaryingCuts

@[expose] public section

/-!
# Rules of section 1.2.1.4 with principal values, off cuts that depend on roots of constants

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsWithPrincipalValuesWithHeads_of_rotated_of_varying`).  The expressions on whose cuts the rule says nothing are polynomials in
the variable with a coefficient that is not 0, so the cuts are thin.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_of_varying [] [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts_holds_complex (by decide) (by decide) (fun E env hc => by
    have ha := ne_zero_of_conditionHoldsWithPrincipalValues hc "a" (by decide)
    have hc' := ne_zero_of_conditionHoldsWithPrincipalValues hc "c" (by decide)
    exact List.forall_mem_cons.2
      ⟨variesNear_linear rfl rfl (mul_ne_zero (by simp [evalWithPowers]) hc'), List.forall_mem_cons.2
      ⟨variesNear_linear rfl rfl (add_root_of_discriminant_ne_zero ha hc'), nofun⟩⟩) (.inl rfl)

theorem rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_rotated_of_varying [] [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex (by decide) (by decide) (fun E env hc => by
    have ha := ne_zero_of_conditionHoldsWithPrincipalValues hc "a" (by decide)
    have hc' := ne_zero_of_conditionHoldsWithPrincipalValues hc "c" (by decide)
    exact List.forall_mem_cons.2
      ⟨variesNear_linear rfl rfl (mul_ne_zero (by simp [evalWithPowers]) hc'), List.forall_mem_cons.2
      ⟨variesNear_linear rfl rfl (add_root_of_discriminant_ne_zero ha hc'), nofun⟩⟩) (.inl rfl)

end OSR.Rubi
