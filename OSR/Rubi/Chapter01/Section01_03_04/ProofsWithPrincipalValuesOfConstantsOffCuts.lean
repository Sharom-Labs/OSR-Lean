module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.ProofsQuarticRationalComplex
import OSR.FractionalPower.PrincipalValues.OrderConditions
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts

@[expose] public section

/-!
# Rules of section 1.3.4 with principal values, whose conditions keep their constants off the cuts

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_constants_off_cut`).  The first list has the
constants under roots, the second the conditions that keep them positive.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem quartic_radicand_eq {a b c d f g : ℂ} (hc : c ≠ 0) (hg : g ≠ 0) (hd : 3 * c * d + -1 * a * f ≠ 0) :
    f / g + 2 * (a / c) * (6 * (a / c) - b / c * (f / g)) / (3 * (d / g) - a / c * (f / g)) =
      (-1 * a * c * f ^ 2 + 12 * a ^ 2 * g ^ 2 + f * (3 * c ^ 2 * d + -1 * 2 * a * b * g)) * (c * g * (3 * c * d + -1 * a * f))⁻¹ - 0 := by
  have h : 3 * (d / g) - a / c * (f / g) = (3 * c * d + -1 * a * f) / (c * g) := by field_simp; ring
  rw [h]
  generalize hD : 3 * c * d + -1 * a * f = D at hd ⊢
  field_simp
  rw [← hD]
  ring

private theorem quartic_binomial_radicand_eq {a c d f g : ℂ} (hc : c ≠ 0) (hg : g ≠ 0) (hd : 3 * c * d + -1 * a * f ≠ 0) :
    f / g + 2 * (a / c) * (6 * (a / c)) / (3 * (d / g) - a / c * (f / g)) =
      (-1 * a * c * f ^ 2 + 12 * a ^ 2 * g ^ 2 + 3 * c ^ 2 * d * f) * (c * g * (3 * c * d + -1 * a * f))⁻¹ - 0 := by
  have h := quartic_radicand_eq (b := 0) hc hg hd
  simp only [zero_div, zero_mul, sub_zero, mul_zero, add_zero] at h ⊢
  rw [h]
  ring

theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm_holds_with_principal_values :
    rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm.HoldsWithPrincipalValuesWithHeads rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.app2 .div (.var "f") (.var "g")) (.app2 .div (.app2 .mul (.app2 .mul (.int 2) (.app2 .div (.var "a") (.var "c"))) (.app2 .sub (.app2 .mul (.int 6) (.app2 .div (.var "a") (.var "c"))) (.app2 .mul (.app2 .div (.var "b") (.var "c")) (.app2 .div (.var "f") (.var "g"))))) (.app2 .sub (.app2 .mul (.int 3) (.app2 .div (.var "d") (.var "g"))) (.app2 .mul (.app2 .div (.var "a") (.var "c")) (.app2 .div (.var "f") (.var "g")))))]
    [.gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.int 12) (.pow (.var "a") (.int 2))) (.pow (.var "g") (.int 2)))) (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
    rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm_holds_complex (by decide) fun _ _ hc => by
      simp only [List.forall_mem_cons, List.forall_mem_nil, ConditionHoldsWithPrincipalValues, evalWithPowers, complexWithHeads_pow_eq_cpow] at hc
      push_cast at hc
      simp only [Complex.cpow_ofNat, Complex.cpow_neg_one] at hc
      obtain ⟨⟨-, -, h⟩, ⟨-, -, hc⟩, ⟨-, -, hg⟩, ⟨-, -, hd⟩, -⟩ := hc
      refine List.forall_mem_cons.2 ⟨off_cut_of_lt h ?_, List.forall_mem_nil _⟩
      simp only [evalWithPowers]
      push_cast
      exact quartic_radicand_eq hc hg hd

theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm_holds_with_principal_values :
    rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm.HoldsWithPrincipalValuesWithHeads rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.app2 .div (.var "f") (.var "g")) (.app2 .div (.app2 .mul (.app2 .mul (.int 2) (.app2 .div (.var "a") (.var "c"))) (.app2 .sub (.app2 .mul (.int 6) (.app2 .div (.var "a") (.var "c"))) (.app2 .mul (.app2 .div (.var "b") (.var "c")) (.app2 .div (.var "f") (.var "g"))))) (.app2 .sub (.app2 .mul (.int 3) (.app2 .div (.var "d") (.var "g"))) (.app2 .mul (.app2 .div (.var "a") (.var "c")) (.app2 .div (.var "f") (.var "g")))))]
    [.gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.int 12) (.pow (.var "a") (.int 2))) (.pow (.var "g") (.int 2)))) (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
    rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm_holds_complex (by decide) fun _ _ hc => by
      simp only [List.forall_mem_cons, List.forall_mem_nil, ConditionHoldsWithPrincipalValues, evalWithPowers, complexWithHeads_pow_eq_cpow] at hc
      push_cast at hc
      simp only [Complex.cpow_ofNat, Complex.cpow_neg_one] at hc
      obtain ⟨⟨-, -, h⟩, ⟨-, -, hc⟩, ⟨-, -, hg⟩, ⟨-, -, hd⟩, -⟩ := hc
      refine List.forall_mem_cons.2 ⟨off_cut_of_lt h ?_, List.forall_mem_nil _⟩
      simp only [evalWithPowers]
      push_cast
      exact quartic_radicand_eq hc hg hd

theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm_holds_with_principal_values :
    rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm.HoldsWithPrincipalValuesWithHeads rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.app2 .div (.var "f") (.var "g")) (.app2 .div (.app2 .mul (.app2 .mul (.int 2) (.app2 .div (.var "a") (.var "c"))) (.app2 .mul (.int 6) (.app2 .div (.var "a") (.var "c")))) (.app2 .sub (.app2 .mul (.int 3) (.app2 .div (.var "d") (.var "g"))) (.app2 .mul (.app2 .div (.var "a") (.var "c")) (.app2 .div (.var "f") (.var "g")))))]
    [.gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.int 12) (.pow (.var "a") (.int 2))) (.pow (.var "g") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "c") (.int 2))) (.var "d")) (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
    rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm_holds_complex (by decide) fun _ _ hc => by
      simp only [List.forall_mem_cons, List.forall_mem_nil, ConditionHoldsWithPrincipalValues, evalWithPowers, complexWithHeads_pow_eq_cpow] at hc
      push_cast at hc
      simp only [Complex.cpow_ofNat, Complex.cpow_neg_one] at hc
      obtain ⟨⟨-, -, h⟩, ⟨-, -, hc⟩, ⟨-, -, hg⟩, ⟨-, -, hd⟩, -⟩ := hc
      refine List.forall_mem_cons.2 ⟨off_cut_of_lt h ?_, List.forall_mem_nil _⟩
      simp only [evalWithPowers]
      push_cast
      exact quartic_binomial_radicand_eq hc hg hd

theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm_holds_with_principal_values :
    rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm.HoldsWithPrincipalValuesWithHeads rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.app2 .add (.app2 .div (.var "f") (.var "g")) (.app2 .div (.app2 .mul (.app2 .mul (.int 2) (.app2 .div (.var "a") (.var "c"))) (.app2 .mul (.int 6) (.app2 .div (.var "a") (.var "c")))) (.app2 .sub (.app2 .mul (.int 3) (.app2 .div (.var "d") (.var "g"))) (.app2 .mul (.app2 .div (.var "a") (.var "c")) (.app2 .div (.var "f") (.var "g")))))]
    [.gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.int 12) (.pow (.var "a") (.int 2))) (.pow (.var "g") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "c") (.int 2))) (.var "d")) (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
    rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm_holds_complex (by decide) fun _ _ hc => by
      simp only [List.forall_mem_cons, List.forall_mem_nil, ConditionHoldsWithPrincipalValues, evalWithPowers, complexWithHeads_pow_eq_cpow] at hc
      push_cast at hc
      simp only [Complex.cpow_ofNat, Complex.cpow_neg_one] at hc
      obtain ⟨⟨-, -, h⟩, ⟨-, -, hc⟩, ⟨-, -, hg⟩, ⟨-, -, hd⟩, -⟩ := hc
      refine List.forall_mem_cons.2 ⟨off_cut_of_lt h ?_, List.forall_mem_nil _⟩
      simp only [evalWithPowers]
      push_cast
      exact quartic_binomial_radicand_eq hc hg hd

end OSR.Rubi
