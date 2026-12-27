module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedCubeRoots
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.1.3.4: substitutions with cube and fourth roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.conditions rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.body rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.result rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.integrals
      rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.substs := by
  refine L.two_integrals_substitution_in_second_holds (derivative% (ruleForSubstitutionVariable rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution))
    (derivative% (ruleForSecondIntegral rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution)) rfl rfl rfl (by decide) fun env hc t hF hN => ?_
  have h2 : TermIsDefined I P env (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) :=
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc.2.1
  simp only [rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF h2 ⊢
  obtain ⟨h1, -, c0⟩ := hc
  have hd := InterpretationLaws.of_int_or_of_not_dvd 1 3 (by decide) (by norm_num) h2.2
  obtain ⟨q1, q2, q0, h0, -⟩ := L.pow_eq_unit_fraction_pow_zpow (q := 3⁻¹) 3 1 1 0 hd
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h, inv_zero])
  obtain ⟨k1, k2, k3, k4, k5⟩ := div_cube_root_mul_eq_two_integrands L h1 a0 (mul_ne_zero c0 q0) (by rw [q2]; field_simp) hF.1
    (right_ne_zero_of_mul hF.2)
  have g : ¬a = 0 ∧ ((∃ n : ℤ, (3 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬b * a⁻¹ = 0)) ∨ P.powDefined (b * a⁻¹) 3⁻¹) := ⟨a0, .inr q1⟩
  exact ⟨⟨g, hF.1, k1⟩, ⟨⟨g, hF.1⟩, k2⟩, k3, ⟨⟨g, mul_ne_zero three_ne_zero k4⟩, g, k4⟩, k5⟩

theorem rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.heads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.heads], fun E _ => rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.heads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution.heads], fun E _ => rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.conditions rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.body rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.result rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.integrals
      rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.substs := by
  refine L.two_integrals_substitution_in_second_holds (derivative% (ruleForSubstitutionVariable rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio))
    (derivative% (ruleForSecondIntegral rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio)) rfl rfl rfl (by decide) fun env hc t hF hN => ?_
  have h2 : TermIsDefined I P env (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) :=
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc.2.1
  simp only [rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio] at hc hF ⊢
  read_derived at hc hF h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF h2 ⊢
  obtain ⟨h1, -, c0⟩ := hc
  have hd := InterpretationLaws.of_int_or_of_not_dvd 1 3 (by decide) (by norm_num) h2.2
  obtain ⟨q1, q2, q0, h0, -⟩ := L.pow_eq_unit_fraction_pow_zpow (q := 3⁻¹) 3 1 1 0 hd
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h, inv_zero])
  obtain ⟨k1, k2, k3, k4, k5⟩ := div_cube_root_mul_eq_two_integrands L h1 a0 (mul_ne_zero c0 (mul_ne_zero (neg_ne_zero.2 one_ne_zero) q0))
    (by rw [mul_pow, q2]; field_simp) hF.1
    (right_ne_zero_of_mul hF.2)
  have g : ¬a = 0 ∧ ((∃ n : ℤ, (3 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬-1 * b * a⁻¹ = 0)) ∨ P.powDefined (-1 * b * a⁻¹) 3⁻¹) := ⟨a0, .inr q1⟩
  exact ⟨⟨g, hF.1, k1⟩, ⟨⟨g, hF.1⟩, k2⟩, k3, ⟨⟨g, mul_ne_zero three_ne_zero k4⟩, g, k4⟩, k5⟩

theorem rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.heads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.heads], fun E _ => rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.heads rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio.heads], fun E _ => rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitutionNegativeRatio_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
