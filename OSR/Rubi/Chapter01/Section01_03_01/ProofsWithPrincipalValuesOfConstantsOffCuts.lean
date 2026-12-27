module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.ProofsRules002To018OfCubicPowerAndLinearPowerByRewriting
import OSR.FractionalPower.PrincipalValues.OrderConditions
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts

@[expose] public section

/-!
# Rules of section 1.3.1 with principal values, whose conditions keep their constants off the cuts

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_constants_off_cut`).  The first list has the
constants under roots, the second the conditions that keep them positive.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_01Rule004CubicPowerRewritingNondegenerate_holds_with_principal_values :
    rubi01_03_01Rule004CubicPowerRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_constants_off_cut
    [.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))]
    [.ge (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0)]
    rubi01_03_01Rule004CubicPowerRewritingNondegenerate_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_le (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingNondegenerate_holds_with_principal_values :
    rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_constants_off_cut
    [.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))]
    [.ge (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0)]
    rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingNondegenerate_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_le (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

end OSR.Rubi
