module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsComplexExteriorScaledArcsine
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsLinearArcsineOfInverseQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsSingleArctanOfInverseQuarticTrinomial
import OSR.FractionalPower.PrincipalValues.OrderConditions
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts

@[expose] public section

/-!
# Rules of section 1.2.2.1 with principal values, whose conditions keep their constants off the cuts

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_constants_off_cut`).  The first list has the
constants under roots, the second the conditions that keep them positive.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")),
      .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))]
    [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
    rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩⟩

theorem rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))]
    [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
    rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")),
      .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))]
    [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
    rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩⟩

theorem rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")),
      .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))]
    [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
    rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩⟩

theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")),
      .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))]
    [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
    rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩⟩

end OSR.Rubi
