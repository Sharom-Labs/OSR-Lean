module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsCenteredQuarticCharts
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsPalindromicQuarticCharts
import OSR.FractionalPower.PrincipalValues.OrderConditions
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts

@[expose] public section

/-!
# Rules of section 1.3.2 with principal values, whose conditions keep their constants off the cuts

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_constants_off_cut`).  The first list has the
constants under roots, the second the conditions that keep them positive.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .sub (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .sub (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "e")))))]
    [.gt (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 0)]
    rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .sub (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .sub (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "e")))))]
    [.gt (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 0)]
    rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .sub (.app2 .mul (.int 0) (.var "d")) (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .sub (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "e")))))]
    [.gt (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 0)]
    rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .sub (.app2 .mul (.int 0) (.var "d")) (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .sub (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "e")))))]
    [.gt (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e")))))) (.int 0)]
    rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app1 .neg (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .sub (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .sub (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "e"))))))]
    [.gt (.int 0) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e"))))))]
    rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app1 .neg (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .sub (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .sub (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "e"))))))]
    [.gt (.int 0) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e"))))))]
    rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app1 .neg (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .sub (.app2 .mul (.int 0) (.var "d")) (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .sub (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "e"))))))]
    [.gt (.int 0) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e"))))))]
    rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app1 .neg (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .sub (.app2 .mul (.int 0) (.var "d")) (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "e")))) (.app2 .mul (.var "C") (.app2 .sub (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "e"))))))]
    [.gt (.int 0) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.int (-8)) (.var "A")) (.pow (.var "e") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "e"))))))]
    rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .sub (.app2 .mul (.int 2) (.var "a")) (.var "c"))]
    [.gt (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c")))) (.int 0)]
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .sub (.app2 .mul (.int 2) (.var "a")) (.var "c"))]
    [.gt (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c")))) (.int 0)]
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app1 .neg (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .sub (.app2 .mul (.int 2) (.var "a")) (.var "c")))]
    [.gt (.int 0) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c"))))]
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm_holds_with_principal_values :
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.HoldsWithPrincipalValuesWithHeads rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app1 .neg (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .sub (.app2 .mul (.int 2) (.var "a")) (.var "c")))]
    [.gt (.int 0) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.var "c"))))]
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨off_cut_of_lt (hc _ (List.mem_cons_self ..)).2.2 (by simp only [evalWithPowers, complexWithHeads_pow_eq_cpow]; push_cast; simp only [Complex.cpow_ofNat, Complex.cpow_neg_one]; ring), List.forall_mem_nil _⟩

end OSR.Rubi
