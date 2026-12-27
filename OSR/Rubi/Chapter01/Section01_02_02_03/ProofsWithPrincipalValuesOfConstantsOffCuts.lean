module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsComplexExteriorScaledEllipticE
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsComplexExteriorWeightedTrinomial
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsLinearArcsineOfWeightedInverseQuartic
import OSR.FractionalPower.PrincipalValues.OrderConditions
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts

@[expose] public section

/-!
# Rules of section 1.2.2.3 with principal values, whose conditions keep their constants off the cuts

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_constants_off_cut`).  The first list has the
constants under roots, the second the conditions that keep them positive.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")),
      .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))]
    [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .gt (.int 0) (.var "a"),
      .gt (.var "c") (.int 0)]
    rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩⟩

theorem rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")]
    [.gt (.int 0) (.var "a"),
      .gt (.var "c") (.int 0)]
    rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨.inl (by simpa [evalWithPowers] using neg_mul_mem_slitPlane (by simpa [evalWithPowers] using (hc _ (List.mem_cons_self ..)).2.2) (by simpa [evalWithPowers] using (hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2)), List.forall_mem_nil _⟩

theorem rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_with_principal_values :
    rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")),
      .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))]
    [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "a") (.int (-1))))]
    rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩⟩

end OSR.Rubi
